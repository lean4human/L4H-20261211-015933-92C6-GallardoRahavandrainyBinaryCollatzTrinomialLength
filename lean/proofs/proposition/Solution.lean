import Target

open Polynomial

private abbrev BinaryPoly := Polynomial (ZMod 2)

private noncomputable def BinaryCollatz.oddPart (p : BinaryPoly) : BinaryPoly :=
  p.divByMonic (X ^ p.rootMultiplicity 0 * (X + 1) ^ p.rootMultiplicity 1)

private theorem BinaryCollatz.otherRoot (a b : ZMod 2) (e : ℕ) (h : a ≠ b) :
    (((X - C b) : BinaryPoly) ^ e).rootMultiplicity a = 0 := by
  apply rootMultiplicity_eq_zero
  simp [IsRoot.def, sub_ne_zero.mpr h]

private theorem BinaryCollatz.strip (a b : ℕ) (p : BinaryPoly)
    (h0 : ¬ IsRoot p 0) (h1 : ¬ IsRoot p 1) :
    BinaryCollatz.oddPart (X ^ a * (X + 1) ^ b * p) = p := by
  have hp : p ≠ 0 := fun h => h0 (by simp [h])
  have hx : (X : BinaryPoly) = X - C 0 := by simp
  have hx1 : (X + 1 : BinaryPoly) = X - C 1 := by
    rw [sub_eq_add_neg, ← C_neg, show (-(1 : ZMod 2)) = 1 by decide, C_1]
  have hM : (X ^ a * (X + 1) ^ b : BinaryPoly).Monic := by
    rw [hx1]
    exact (monic_X.pow a).mul ((monic_X_sub_C 1).pow b)
  have r0 : (X ^ a * (X + 1) ^ b * p).rootMultiplicity 0 = a := by
    rw [rootMultiplicity_mul (mul_ne_zero hM.ne_zero hp), rootMultiplicity_eq_zero h0, add_zero]
    nth_rw 1 [hx]
    rw [hx1, rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero (0 : ZMod 2)))
        (pow_ne_zero _ (X_sub_C_ne_zero (1 : ZMod 2))))]
    rw [rootMultiplicity_X_sub_C_pow, BinaryCollatz.otherRoot 0 1 _ (by decide), add_zero]
  have r1 : (X ^ a * (X + 1) ^ b * p).rootMultiplicity 1 = b := by
    rw [rootMultiplicity_mul (mul_ne_zero hM.ne_zero hp), rootMultiplicity_eq_zero h1, add_zero]
    nth_rw 1 [hx]
    rw [hx1, rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero (0 : ZMod 2)))
        (pow_ne_zero _ (X_sub_C_ne_zero (1 : ZMod 2))))]
    rw [BinaryCollatz.otherRoot 1 0 _ (by decide), rootMultiplicity_X_sub_C_pow, zero_add]
  unfold BinaryCollatz.oddPart
  rw [r0, r1, mul_divByMonic_cancel_left _ hM]

private noncomputable def BinaryCollatz.multiplier : BinaryPoly := X ^ 2 + X + 1

private noncomputable def BinaryCollatz.term (n : ℕ) : BinaryPoly := X ^ n + X + 1

private theorem BinaryCollatz.oddTerm0 :
    BinaryCollatz.oddPart (BinaryCollatz.term 8) = BinaryCollatz.term 8 := by
  simpa only [pow_zero, one_mul] using BinaryCollatz.strip 0 0 (BinaryCollatz.term 8)
    (by simp [BinaryCollatz.term, IsRoot.def]) (by simp [BinaryCollatz.term, IsRoot.def]; decide)

private theorem BinaryCollatz.oddTerm1 :
    BinaryCollatz.oddPart (1 + BinaryCollatz.multiplier * BinaryCollatz.term 8) =
      BinaryCollatz.term 4 := by
  have h : (1 + BinaryCollatz.multiplier * BinaryCollatz.term 8 : BinaryPoly) =
      X ^ 3 * (X + 1) ^ 3 * BinaryCollatz.term 4 := by
    unfold BinaryCollatz.multiplier BinaryCollatz.term
    linear_combination
      (-(X^9 : BinaryPoly) - X^8 - X^7 - 2*X^6 - 3*X^5 - 2*X^4 + X^2 + X + 1) *
        (CharTwo.two_eq_zero : (2 : BinaryPoly) = 0)
  rw [h]
  exact BinaryCollatz.strip 3 3 _ (by simp [BinaryCollatz.term, IsRoot.def])
    (by simp [BinaryCollatz.term, IsRoot.def]; decide)

private theorem BinaryCollatz.oddTerm2 :
    BinaryCollatz.oddPart (1 + BinaryCollatz.multiplier * BinaryCollatz.term 4) = 1 := by
  have h : (1 + BinaryCollatz.multiplier * BinaryCollatz.term 4 : BinaryPoly) = X ^ 3 * (X + 1) ^ 3 := by
    unfold BinaryCollatz.multiplier BinaryCollatz.term
    linear_combination (-(X^5 : BinaryPoly) - X^4 + X^2 + X + 1) *
      (CharTwo.two_eq_zero : (2 : BinaryPoly) = 0)
  rw [h, ← mul_one (X ^ 3 * (X + 1) ^ 3 : BinaryPoly)]
  exact BinaryCollatz.strip 3 3 _ (by simp [IsRoot.def]) (by simp [IsRoot.def])

private theorem BinaryCollatz.evenStable :
    1 + BinaryCollatz.multiplier * 1 = (X * (X + 1) : BinaryPoly) := by
  unfold BinaryCollatz.multiplier
  linear_combination (CharTwo.two_eq_zero : (2 : BinaryPoly) = 0)

private theorem BinaryCollatz.oddStable :
    BinaryCollatz.oddPart (1 + BinaryCollatz.multiplier * 1) = 1 := by
  rw [BinaryCollatz.evenStable]
  simpa only [pow_one, mul_one] using
    BinaryCollatz.strip 1 1 (1 : BinaryPoly) (by simp [IsRoot.def]) (by simp [IsRoot.def])

private noncomputable def BinaryCollatz.orbit : ℕ → BinaryPoly :=
  Nat.rec (BinaryCollatz.oddPart (BinaryCollatz.term 8))
    (fun _ previous => BinaryCollatz.oddPart (1 + BinaryCollatz.multiplier * previous))

private theorem BinaryCollatz.stable (k : ℕ) (hk : 2 ≤ k) : BinaryCollatz.orbit k = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero =>
    change BinaryCollatz.oddPart (1 + BinaryCollatz.multiplier *
      BinaryCollatz.oddPart (1 + BinaryCollatz.multiplier *
        BinaryCollatz.oddPart (BinaryCollatz.term 8))) = 1
    rw [BinaryCollatz.oddTerm0, BinaryCollatz.oddTerm1, BinaryCollatz.oddTerm2]
  | succ j hj =>
    change BinaryCollatz.oddPart (1 + BinaryCollatz.multiplier * BinaryCollatz.orbit (2 + j)) = 1
    rw [hj, BinaryCollatz.oddStable]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let stableTimes : Set ℕ := {t | 1 ≤ t ∧ ∀ k : ℕ, t ≤ k →
    (if k = 0 then BinaryCollatz.term 8 else
      1 + BinaryCollatz.multiplier * BinaryCollatz.orbit (k - 1)) = X * (X + 1) ∧
    BinaryCollatz.orbit k = 1}
  have hClaim : sInf stableTimes + 1 = 5 :=
    h 8 2 (by decide) (by decide) (by decide) (by decide)
  have hThree : 3 ∈ stableTimes := by
    refine ⟨by decide, fun k hk => ⟨?_, BinaryCollatz.stable k (by omega)⟩⟩
    rw [if_neg (by omega), BinaryCollatz.stable (k - 1) (by omega), BinaryCollatz.evenStable]
  have hInf : sInf stableTimes ≤ 3 := Nat.sInf_le hThree
  omega
