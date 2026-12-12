import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n s : ℕ, 4 ≤ n → 1 ≤ s → 2 ^ (s + 1) ≤ n → n < 2 ^ (s + 2) →
    let x : Polynomial (ZMod 2) := Polynomial.X
    let multiplier := x ^ 2 + x + 1
    let start := x ^ n + x + 1
    let oddPart (p : Polynomial (ZMod 2)) :=
      Polynomial.divByMonic p (x ^ (p.rootMultiplicity 0) * (x + 1) ^ (p.rootMultiplicity 1))
    let oddStep (p : Polynomial (ZMod 2)) := oddPart (1 + multiplier * p)
    let oddTerm (k : ℕ) :=
      Nat.rec (motive := fun _ => Polynomial (ZMod 2))
        (oddPart start) (fun _ previous => oddStep previous) k
    let evenTerm (k : ℕ) := if k = 0 then start else 1 + multiplier * oddTerm (k - 1)
    let m : ℕ := sInf {t : ℕ | 1 ≤ t ∧ ∀ k : ℕ, t ≤ k →
      evenTerm k = x * (x + 1) ∧ oddTerm k = 1}
    m + 1 = 2 ^ s + 1
