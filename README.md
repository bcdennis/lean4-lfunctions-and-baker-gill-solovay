# Analytic Number Theory ($L$-Functions, Kronecker, Davenport–Heilbronn) & Concrete Baker–Gill–Solovay in Lean 4

Pure, zero-`sorry`, zero-custom-axiom Lean 4 (`v4.38.0-rc2`) formalizations built on upstream [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`88bfd8473b7ec6a71ce3833ccd437e8b701767b4`) and independently verified by Lean's zero-trust kernel verifier [`con-leche --verified`](https://github.com/leanprover/lean4) (**1,253 declarations accepted**, zero warnings, zero numerical tables or floating-point trust).

## Contents

### Analytic Number Theory

| Module | Lines | `con-leche` Decls | Main Results |
|---|---:|---:|---|
| [`ConjugationSymmetry.lean`](LFunctionsAndBGS/NumberTheory/LSeries/ConjugationSymmetry.lean) | 226 | 46 | Global conjugation symmetry on $\mathbb{C}$ for `WeakFEPair.Λ₀`/`Λ`, Hurwitz/cosine/sine/exponential zeta functions, `ZMod.LFunction`/`completedLFunction`, and `DirichletCharacter.LFunction_inv_conj` / `completedLFunction_inv_conj`. |
| [`DedekindZetaGaussian.lean`](LFunctionsAndBGS/NumberTheory/NumberField/QuadraticField/DedekindZetaGaussian.lean) | 591 | 66 | Ideal norm count `GaussianInt.card_ideal_absNorm_eq` and concrete Dedekind zeta factorization $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s)\,L(s,\chi_4)$ (`dedekindZeta_eq_riemannZeta_mul_LFunction_of_discr_eq_neg_four`). |
| [`Kronecker.lean`](LFunctionsAndBGS/NumberTheory/DiophantineApproximation/Kronecker.lean) | 670 | 30 | `Real.linearIndependent_log_primes`, Harald Bohr's 1914 mean-value proof of Kronecker's simultaneous Diophantine approximation theorem (`Complex.exists_norm_exp_mul_I_sub_lt`), and prime-power phase matching (`Complex.exists_norm_natCast_cpow_neg_mul_I_sub_lt`). |
| [`DavenportHeilbronn/Basic.lean`](LFunctionsAndBGS/NumberTheory/LSeries/DavenportHeilbronn/Basic.lean) | 623 | 78 | Primitive character $\chi_5 \pmod 5$, Davenport–Heilbronn function `davenportHeilbronn` ($f_{\mathrm{DH}}$) and `completedDavenportHeilbronn` ($\Lambda_{\mathrm{DH}}$), entireness on $\mathbb{C}$, conjugation symmetry, and functional equation $\Lambda_{\mathrm{DH}}(1 - s) = \Lambda_{\mathrm{DH}}(s)$. |
| [`DavenportHeilbronn/OffLineZeros.lean`](LFunctionsAndBGS/NumberTheory/LSeries/DavenportHeilbronn/OffLineZeros.lean) | 1,193 | 76 | Purely conceptual proof of infinitely many off-line zeros in both half-planes: `infinite_completedDavenportHeilbronn_zeros_one_lt_re` ($\operatorname{Re} s > 1$) and `infinite_completedDavenportHeilbronn_zeros_re_lt_zero` ($\operatorname{Re} s < 0$), via the Euler-product ratio $|L(\sigma,\mathbf{1}_5)|/|L(\sigma,\chi_5^2)|$, real sign twist, Bohr–Kronecker approximation, and the Minimum Modulus Principle. |

### Computational Complexity & Relativization

| Module | Lines | `con-leche` Decls | Main Results |
|---|---:|---:|---|
| [`PolyTime.lean`](LFunctionsAndBGS/Computability/TuringMachine/PolyTime.lean) | 502 | 132 | Concrete binary decision classes `Turing.FinTM2.InTM2`, `InP`, `InNP` on Mathlib's `Turing.FinTM2`, with constructive witness-stripping proof `Turing.FinTM2.inP_subset_inNP`. |
| [`OracleTM2.lean`](LFunctionsAndBGS/Computability/TuringMachine/OracleTM2.lean) | 950 | 376 | Concrete multi-stack oracle Turing machine `Turing.OracleTM2` with explicit `.query` instruction, query-count & query-length bounds (`card_traceQueries_le`, `traceQueries_len_le`), oracle-agreement invariance (`iterate_step_congr_oracle`), `Countable OracleTM2`, and relativized classes `InP`, `InNP`, `inP_subset_inNP`. |
| [`BakerGillSolovay/Separation.lean`](LFunctionsAndBGS/Computability/TuringMachine/BakerGillSolovay/Separation.lean) | 610 | 128 | `unaryWitnessLang_inNP` and `exists_oracle_P_ne_NP` ($\exists B,\, \mathrm{P}^B \neq \mathrm{NP}^B$) by diagonalization with a pure-$\mathbb{N}$ exponential-vs-polynomial separation. |
| [`BakerGillSolovay/Collapse.lean`](LFunctionsAndBGS/Computability/TuringMachine/BakerGillSolovay/Collapse.lean) | 1,034 | 320 | `exists_oracle_P_eq_NP` ($\exists A,\, \mathrm{P}^A = \mathrm{NP}^A$) via a universal bounded-halting oracle $A$ and an explicit 7-stack Horner-evaluation polynomial-time query-builder `OracleTM2`. |
| [`BakerGillSolovay.lean`](LFunctionsAndBGS/Computability/TuringMachine/BakerGillSolovay.lean) | 45 | 1 | Combined relativization theorem `Turing.OracleTM2.baker_gill_solovay`: $(\exists A,\, \forall L,\, \mathrm{InP}\,A\,L \leftrightarrow \mathrm{InNP}\,A\,L) \land (\exists B,\, \exists L,\, \mathrm{InNP}\,B\,L \land \neg \mathrm{InP}\,B\,L)$. |
| [`Audit.lean`](LFunctionsAndBGS/Audit.lean) | 55 | — | Automated `#print axioms` audit across all 31 headline theorems. |

## Build & Verification

### 1. Build and Axiom Audit

```bash
lake exe cache get
lake build LFunctionsAndBGS LFunctionsAndBGS.Audit
```

`lake build LFunctionsAndBGS.Audit` prints `#print axioms` for all 31 headline theorems, confirming that every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

### 2. Independent Zero-Trust Kernel Check (`con-leche --verified`)

```bash
LP=$(lake env printenv LEAN_PATH)
CL=$(lake env which con-leche)
for mod in \
  LFunctionsAndBGS.NumberTheory.LSeries.ConjugationSymmetry \
  LFunctionsAndBGS.NumberTheory.NumberField.QuadraticField.DedekindZetaGaussian \
  LFunctionsAndBGS.NumberTheory.DiophantineApproximation.Kronecker \
  LFunctionsAndBGS.NumberTheory.LSeries.DavenportHeilbronn.Basic \
  LFunctionsAndBGS.NumberTheory.LSeries.DavenportHeilbronn.OffLineZeros \
  LFunctionsAndBGS.Computability.TuringMachine.PolyTime \
  LFunctionsAndBGS.Computability.TuringMachine.OracleTM2 \
  LFunctionsAndBGS.Computability.TuringMachine.BakerGillSolovay.Separation \
  LFunctionsAndBGS.Computability.TuringMachine.BakerGillSolovay.Collapse \
  LFunctionsAndBGS.Computability.TuringMachine.BakerGillSolovay; do
  "$CL" --verified --olean --module --search-path="$LP" "$mod"
done
```

Verified total: **1,253 declarations accepted** (`--verified`).

## Toolchain & License

* **Lean toolchain:** `leanprover/lean4:v4.38.0-rc2`
* **Mathlib4 pin:** `88bfd8473b7ec6a71ce3833ccd437e8b701767b4`
* **License:** Apache 2.0 (see [`LICENSE`](LICENSE))
* **Development note:** Developed with AI assistance and machine-checked end-to-end by both the Lean 4 kernel (`#print axioms`) and `con-leche --verified`.
