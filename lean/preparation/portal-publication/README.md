# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gallardo and Rahavandrainy’s Conjecture 3.3 on the exact Collatz length of binary trinomials

## Original statement

    For every integer $n\ge 4$, start the binary polynomial Collatz transformation at $A=x^n+x+1$. Let $s$ be the greatest positive integer with $2^{s+1}\le n$. Conjecture 3.3 asserts that the even and odd sequences both have length $r_A=2^s+1$, using the common length defined by the terminal pair below.
    
    The authors’ example on page 9 already refutes the formula. For $n=32$, the first $1$ is $A_{17}$, so the table counts nine odd terms. The terminal pair first occurs at $m=9$, which gives $r_A=10$. The formula predicts $17$ because $s=4$.

## Source or original work

    Luis H. Gallardo and Olivier Rahavandrainy, A variant of Collatz’s Conjecture over Binary Polynomials, arXiv:2510.07530v1, 8 October 2025. Conjecture 3.3 in Section 3.2, page 10.

## Definitions and assumptions

    Work in $\mathbb F_2[x]$ and put $M_1=x^2+x+1$. For a nonzero polynomial $P$, let $v_x(P)$ and $v_{x+1}(P)$ be the largest nonnegative exponents for which the corresponding powers of $x$ and $x+1$ divide $P$. Its odd part is
    $$
    \operatorname{oddPart}(P)=\frac{P}{x^{v_x(P)}(x+1)^{v_{x+1}(P)}}.
    $$
    Define $A_0=A$, $A_1=\operatorname{oddPart}(A_0)$ and, for every integer $k\ge 1$, set
    $$
    A_{2k}=1+M_1 A_{2k-1},\qquad A_{2k+1}=\operatorname{oddPart}(A_{2k}).
    $$
    As in the derivation following Conjecture 3.3, use $r_A=m+1$ for the common length, where $m$ is the least positive integer such that $A_{2k}=x(x+1)$ and $A_{2k+1}=1$ for every integer $k\ge m$.

## Source attribution

Authors: Luis H. Gallardo, Olivier Rahavandrainy

Location: Section 3.2, page 10, Conjecture 3.3. The counterexample is the degree thirty-two row of the first table of Section 3.2 on page 9. The recurrence is on pages 3 and 4. Corollary 2.9 and the derivation following Conjecture 3.3 specify the common length.

Registration kind: `written-result`

Luis H. Gallardo and Olivier Rahavandrainy proposed the formula and published the degree thirty-two orbit in the same preprint. Their table counts nine odd terms through the first one. Their terminal-pair convention gives common length ten, while the conjecture gives seventeen.

Previous manuscript commit: `81ec0d74be29b9abe8588a124e58643953ff0d43`

## 中文题面

对每个整数 $n\ge 4$，以 $A=x^n+x+1$ 为起点作二元多项式 Collatz 变换。令 $s$ 为满足 $2^{s+1}\le n$ 的最大正整数。猜想 3.3 断言偶、奇子序列都具有长度 $r_A=2^s+1$，其中共同长度按终止对约定定义。

作者在第 9 页给出的算例已否定该公式。取 $n=32$，首次出现的 $1$ 是 $A_{17}$，所以表中计入九个奇项。终止对首次出现在 $m=9$，故 $r_A=10$。此时 $s=4$，猜想公式给出 $17$。
