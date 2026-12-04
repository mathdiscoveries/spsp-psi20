# Two 37-Digit 20-Base Strong Pseudoprimes (`ψ_20 ≤ n₁ < 2^121`), Order Criteria, and Exact Sieve Laws (Lean 4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490765.svg)](https://doi.org/10.5281/zenodo.24490765)

**Author:** Tyler B. Hughes  
**Disclosure:** Generated and mechanically checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof.  
**Companion page & manuscript:** https://mathdiscoveries.org/results/spsp-psi20

## Summary

This repository is a self-contained Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization (103 verified declarations, `0 sorry`, `0 native_decide`, standard axioms `[propext, Quot.sound, Classical.choice]` only). Main results: 6 of 8 in pure-kernel Lean 4 (75%, all 6 compared in Palomar: Theorems 1, 2, 5 and Propositions 3, 4, 6; 2 of 8 certificate-only, Propositions 7 and 8 external C-sieve searches; 0 written-only; Conjecture 9 open and not counted). Abstract claims: 6 of 7 in pure-kernel Lean 4 (86%), 1 by certificate only.

| Theorem in `Challenge.lean` | Manuscript claim | Status |
|---|---|---|
| `SpspPsi20Challenge.main_two_witnesses` | **Theorem 1:** Both 37-digit `K2` witnesses `n₁` (121 bits) and `n₂` (123 bits), all 4 Pratt primality proofs, 20-base SPRP (`2..71` via `Nat.nth Nat.Prime`), base-73 strong failure + Fermat pass, and `ψ_20 ≤ n₁ < 2^121` | Pure Lean 4 kernel |
| `SpspPsi20Challenge.psi_20_le_n₁` | Standalone upper bound `ψ_20 ≤ 2481162833436289154832260656117034821` | Pure Lean 4 kernel |
| `SpspPsi20Challenge.k2_fermat_and_sprp_criteria` | **Theorem 2:** `K2` Fermat Legendre criterion and Miller-Rabin 2-adic order/level criteria | Pure Lean 4 kernel |
| `SpspPsi20Challenge.k2_strongLiar_share_and_base2_cap` | **Proposition 3:** Exact strong-liar fraction `(1 + 2·4^(-e))/6`, `p ≡ 3 (mod 4)` base-2 exclusion, and `≤ 3/16` cap | Pure Lean 4 kernel |
| `SpspPsi20Challenge.sieve_admissible_and_wheel` | **Proposition 4 (local count & products):** Exact sieve admissible count `A(b)`, first-wheel modulus `401,120,980,260`, and product of the ten local counts `10,135,125` | Pure Lean 4 kernel |
| `SpspPsi20Challenge.first_wheel_crt_card` | **Proposition 4 (CRT wheel cardinality):** Chinese remainder theorem bijection showing that the simultaneous admissible residue classes in `ZMod 401120980260` (`x ≡ 1 mod 4` and all ten odd-prime predicates for `3 ≤ b ≤ 31`) have exact cardinality `10,135,125` | Pure Lean 4 kernel |
| `SpspPsi20Challenge.k2_jacobsthal_and_cells` | **Theorem 5:** Exact Jacobsthal sum `-(2/b)` and exact `b mod 8` cell identities `4 N_{-+}`, `4 N_{++}` | Pure Lean 4 kernel |
| `SpspPsi20Challenge.k_gen_legendre_of_ratio` | **Proposition 6:** General `K_{a/b}` 2-adic Legendre obstruction | Pure Lean 4 kernel |
| `SpspPsi20Challenge.nth_prime_20` | Grounding witness `Nat.nth Nat.Prime 20 = 73` | Pure Lean 4 kernel |

Theorem 2 adapts the single-base, two-prime case of [Gerhard Jaeschke's
order-signature criterion](https://doi.org/10.1090/S0025-5718-1993-1192971-8)
(Proposition 1) in the `K2` setting. The library also gives an Euler-criterion
form of Jaeschke's `K2` Fermat criterion (Proposition 4 and its base-2 remark).
Proposition 3 uses the resulting base-2 congruence restriction to bound the
strong-liar fraction.

The companion manuscript by Tyler B. Hughes presents this project's two
37-digit witnesses and their upper bound, the exact strong-liar fraction and
base-2 cap, the wheel count, the Jacobsthal cell identities, and the
general-ratio Legendre obstruction.

## Scope & Divergences

- Two external C-sieve searches in the companion manuscript, **Proposition 7** (1,024-shard GMP C sieve over the `1,528,961,196,313,242,172` integers `p` with `10^36 < p(2p − 1) ≤ 10^37`) and **Proposition 8** (external seven-ratio sweep for `p > 173` and `pq ≤ ψ'_17`, projected `1.493 × 10^10` candidates), are outside Lean's kernel and are not included in `Challenge.lean`.
- At `t = 20`, Zhang conjectured `ψ_20 = ψ'_20`. Combined with the reported external determination `ψ'_20 = n₁`, this would give `ψ_20 = n₁`. Lean proves `ψ_20 ≤ n₁`.
- Several compared statements have earlier published forms, credited in `formalization.yaml` with what each credit rests on. Theorem 2: the `K2` Fermat criterion (Arnault 1995, Lemma 3.1). Proposition 3: the general strong-liar count (Monier 1980, Proposition 1), the exact `K2` share (Damgård, Landrock and Pomerance 1993, Theorem 4 and its proof) and the quarter-share and base-2 `3/16` cases (Zhang and Tang 2003; Zhang 2007, (1.6)-(1.7)). Theorem 5: the quadratic character sum (Jacobsthal 1906, Chapter I, Section 2; Weng 2021, arXiv:2102.02702, Lemma A.3) and the consecutive-pair residue counts (Aladov 1896, Theorem 1; Jacobsthal 1906, Chapter III, Section 1; tabulated by Conrad). Proposition 6: Jaeschke 1993, Proposition 3, and Sorenson and Webster 2017, Propositions 2.5 and 2.6.

## Verification

```sh
lake build SpspPsi20 Challenge Solution
lake env lean SpspPsi20/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```

## Prior Work and Antecedents

- **Vaughan R. Pratt**, *"Every prime has a succinct certificate"* (`https://doi.org/10.1137/0204018`) — Recursive primality certification via predecessor factorization and primitive-root witnesses used to certify p1, q1, p2, q2 in Lean.
- **Gerhard Jaeschke**, *"On strong pseudoprimes to several bases"* (`https://doi.org/10.1090/S0025-5718-1993-1192971-8`) — The single-base, two-prime forward direction of Proposition 1 is formalized in SpspPsi20.semiprime_padicValNat_orderOf_eq_of_sprp. The K2 specialization in k2_sprp_iff_two_adic_order incorporates the Fermat condition using the K2 factor relation and yields...
- **Daniel Bleichenbacher**, *"Efficiency and security of cryptosystems based on number theory"* (`https://doi.org/10.3929/ethz-a-001637864`) — Earlier 41-digit (135-bit) composite passing the first 21 prime bases.
- **Zhenxiang Zhang**, *"Two kinds of strong pseudoprimes up to 10^36"* (`https://doi.org/10.1090/S0025-5718-07-01977-1`) — Read pp. 2095-2098 (a copy obtained through university access). With P_R(n) = SB(n)/phi(n) (1.2), p. 2095, p. 2097 states, citing Zhang and Tang (2003, Section 5) for the proof: "(1.6) P_R(n) = 1/4 <=> either n = pq is a K2-number with p = 3 mod 4 or n is...
- **Zhenxiang Zhang and Min Tang**, *"Finding strong pseudoprimes to several bases. II"* (`https://doi.org/10.1090/S0025-5718-03-01545-X`) — Read pp. 2085-2087 and 2095-2096 (an open copy of the journal PDF). With PR(n) = SB(n)/phi(n) (1.2), p. 2087 states "PR(n) = 1/4 <=> either n = pq is a K2-number with p = 3 mod 4 or n is a C3-number" (1.5) and "if n is an spsp(2), then PR(n) = 1/4 <=> n is...
- **Louis Monier**, *"Evaluation and comparison of two efficient probabilistic primality testing algorithms"* (`https://doi.org/10.1016/0304-3975(80)90007-9`) — Read pp. 98 and 101-102 (a copy obtained through university access). Notation, p. 98: nu_0 = v_2(n - 1), nu_i = v_2(p_i - 1), nu = min nu_i, n - 1 = 2^nu_0 n' and p_i - 1 = 2^nu_i p_i'. With L_MR(n) = {1 <= a < n | a^n' = 1 [n] or a^(n' 2^k) = -1 [n] for...
- **Ivan Damgård, Peter Landrock, and Carl Pomerance**, *"Average case error estimates for the strong probable prime test"* (`https://doi.org/10.1090/S0025-5718-1993-1189518-9`) — Read pp. 180 and 186-187 (math.dartmouth.edu/~carlp/PDF/paper88.pdf). Theorem 4, p. 186, lists the numbers (m + 1)(2m + 1) with m + 1, 2m + 1 odd primes as class (i), and the proof, p. 187, gives "Suppose m + 1, 2m + 1 are prime and 2^nu || m. If n = (m +...
- **Amiram Eldar**, *"OEIS A329759: Odd composite numbers k for which the number of witnesses for strong pseudoprimality of k equals phi(k)/4"* (`https://oeis.org/A329759`) — Read. A329759 records the quarter-share sequence and describes the form of its semiprime terms: "The semiprime terms of this sequence are of the form (2*m+1)*(4*m+1) where 2*m+1 and 4*m+1 are primes and m is odd". The quarter-share clause of Proposition 3...
- **Jonathan P. Sorenson and Jonathan Webster**, *"Strong pseudoprimes to twelve prime bases"* (`https://doi.org/10.1090/mcom/3134`) — Read the arXiv v1 preprint, Sections 2.1-2.3. Propositions 2.5 and 2.6, p. 5, which "appeared originally in [Jaeschke]", state: "For primes p and q, if v(p - 1) = v(q - 1) and v(ord_p(a)) = v(ord_q(a)) then (a/p) = (a/q)" and "For primes p and q, if v(p -...
- **Keith Conrad**, *"Quadratic residue patterns modulo a prime"* (`https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QuadraticResiduePatterns.pdf`) — Read in full (8 pages). Section 3, p. 5: "The first work on counting quadratic residue patterns of two or more consecutive terms in F_p^x was by Aladov [1] in 1896. He counted each quadratic residue pattern of length 2 ... The counts of length 2 were...
- **N. Aladow**, *"On the distribution of quadratic residues and nonresidues of a prime P in the series 1, 2, ..., P - 1"* (`http://mi.mathnet.ru/eng/msb/v18/i1/p61`) — N. S. Aladov; the Russian original, "O raspredelenii kvadratichnykh i nekvadratichnykh vychetov prostogo chisla P v ryadu 1, 2, ..., P - 1", is indexed as JFM 27.0146.01 under the transliteration Aladow. Read pp. 61-64 from the page images (a copy obtained...
- **Ernst Jacobsthal**, *"Anwendungen einer Formel aus der Theorie der quadratischen Reste"* (`https://gdz.sub.uni-goettingen.de/id/PPN317964577`) — Read from the page images of the Goettingen digitization (GDZ, PPN317964577; JFM 37.0226.01): printed pp. 5-11 and 24-29, with pp. 7 and 26-27 at full resolution. Chapter I, Section 2, p. 7: for f(a, b, c) = sum_(m=1..p) ((a m^2 + b m + c)/p) and D = b^2 -...
- **Yan Weng**, *"Biases in Moments of Dirichlet Coefficients of Elliptic Curve Families"* (`https://arxiv.org/abs/2102.02702`) — Read Appendix A, printed pp. 42-44 (PDF pp. 43-45), of the arXiv v3 PDF. Lemma A.3, p. 43: "Assume a and b are not both zero mod p and p > 2. Then sum_(t=0..p-1) ((a t^2 + b t + c)/p) = (p - 1)(a/p) if p | b^2 - 4ac, and -(a/p) otherwise." The proof, p....
- **François Arnault**, *"Rabin-Miller primality test: composite numbers which pass it"* (`https://doi.org/10.1090/S0025-5718-1995-1260124-2`) — Read Section 3 and pp. 360-361 (a copy obtained through university access). Section 3, p. 357, takes n = p_1 p_2 with p_1 = 2q + 1 and p_2 = 4q + 1 prime, so p_2 = 2 p_1 - 1 and n is a K2 number, and notes that for b prime to p_1, n is a pseudoprime to...
