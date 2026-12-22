/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
import LFunctionsAndBGS

/-!
# Axiom Audit

Prints the axiom dependencies of every headline theorem in `LFunctionsAndBGS`.
All results must depend exclusively on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (or a subset thereof).
-/

-- Conjugation symmetry for WeakFEPair, Hurwitz, ZMod, and Dirichlet L-functions
#print axioms WeakFEPair.Λ₀_conj
#print axioms WeakFEPair.Λ_conj
#print axioms HurwitzZeta.hurwitzZeta_conj
#print axioms HurwitzZeta.expZeta_conj
#print axioms ZMod.LFunction_conj
#print axioms ZMod.completedLFunction_conj
#print axioms DirichletCharacter.gammaFactor_conj
#print axioms DirichletCharacter.LFunction_inv_conj
#print axioms DirichletCharacter.completedLFunction_inv_conj

-- Dedekind zeta factorization for ℚ(i)
#print axioms GaussianInt.card_ideal_absNorm_eq
#print axioms NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_of_ringEquiv_gaussianInt
#print axioms NumberField.QuadraticField.dedekindZeta_eq_riemannZeta_mul_LFunction_of_discr_eq_neg_four

-- Kronecker's simultaneous Diophantine approximation theorem
#print axioms Real.linearIndependent_log_primes
#print axioms Complex.exists_norm_exp_mul_I_sub_lt
#print axioms Complex.exists_norm_natCast_cpow_neg_mul_I_sub_lt

-- Davenport–Heilbronn function and infinitely many off-line zeros
#print axioms differentiable_davenportHeilbronn
#print axioms differentiable_completedDavenportHeilbronn
#print axioms davenportHeilbronn_conj
#print axioms completedDavenportHeilbronn_conj
#print axioms completedDavenportHeilbronn_one_sub
#print axioms davenportHeilbronn_eq_LSeries
#print axioms exists_davenportHeilbronn_zero_one_lt_re
#print axioms exists_completedDavenportHeilbronn_zero_one_lt_re
#print axioms infinite_completedDavenportHeilbronn_zeros_one_lt_re
#print axioms infinite_completedDavenportHeilbronn_zeros_re_lt_zero

-- Concrete FinTM2 polynomial-time classes, OracleTM2, and Baker–Gill–Solovay
#print axioms Turing.FinTM2.inP_subset_inNP
#print axioms Turing.OracleTM2.inP_subset_inNP
#print axioms Turing.OracleTM2.unaryWitnessLang_inNP
#print axioms Turing.OracleTM2.exists_oracle_P_ne_NP
#print axioms Turing.OracleTM2.exists_oracle_P_eq_NP
#print axioms Turing.OracleTM2.baker_gill_solovay
