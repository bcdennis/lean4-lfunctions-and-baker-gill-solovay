/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
public import Mathlib.NumberTheory.LSeries.ZMod

import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Conjugation Symmetry for Weak FE-Pairs, Hurwitz Zeta, and Dirichlet L-Functions

This file proves global conjugation symmetry on all of `ℂ` for:
* `WeakFEPair.Λ₀` and `WeakFEPair.Λ` with real-valued kernels and boundary data;
* even, odd, cosine, sine, and exponential Hurwitz zeta functions (completed and uncompleted);
* `ZMod.LFunction`, `ZMod.completedLFunction`, and `ZMod.completedLFunction₀`;
* `DirichletCharacter.gammaFactor`, `DirichletCharacter.LFunction`, and
  `DirichletCharacter.completedLFunction` (`L(χ⁻¹, conj s) = conj (L(χ, s))` and
  `Λ(χ⁻¹, conj s) = conj (Λ(χ, s))` unconditionally for all `s : ℂ`).
-/

public section

open Real Complex Filter Asymptotics Set MeasureTheory

open scoped Topology ComplexConjugate

namespace WeakFEPair

/-- Conjugation symmetry for `P.Λ₀` when the kernel and boundary data are real-valued. -/
lemma Λ₀_conj {P : WeakFEPair ℂ}
    (hf : ∀ x, 0 < x → conj (P.f x) = P.f x)
    (hf₀ : conj P.f₀ = P.f₀) (hg₀ : conj P.g₀ = P.g₀) (hε : conj P.ε = P.ε) (s : ℂ) :
    P.Λ₀ (conj s) = conj (P.Λ₀ s) := by
  rw [Λ₀, mellin, mellin, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  simp only [smul_eq_mul, map_mul, cpow_def_of_ne_zero ht0, ← exp_conj,
    ← ofReal_log ht.le, conj_ofReal, map_sub, map_one]
  congr 1
  simp only [f_modif, Pi.add_apply, map_add]
  congr 1
  · by_cases h1 : t ∈ Ioi (1 : ℝ) <;> simp [h1, hf t ht, hf₀]
  · by_cases h2 : t ∈ Ioo (0 : ℝ) 1 <;> simp [h2, hf t ht, hg₀, hε]

/-- Conjugation symmetry for `P.Λ` when the kernel and boundary data are real-valued. -/
lemma Λ_conj {P : WeakFEPair ℂ}
    (hf : ∀ x, 0 < x → conj (P.f x) = P.f x)
    (hf₀ : conj P.f₀ = P.f₀) (hg₀ : conj P.g₀ = P.g₀) (hε : conj P.ε = P.ε) (s : ℂ) :
    P.Λ (conj s) = conj (P.Λ s) := by
  simp [Λ, Λ₀_conj hf hf₀ hg₀ hε, hf₀, hg₀, hε]

end WeakFEPair

namespace HurwitzZeta

/-- Conjugation symmetry for `completedHurwitzZetaEven₀`. -/
@[simp]
lemma completedHurwitzZetaEven₀_conj (a : UnitAddCircle) (s : ℂ) :
    completedHurwitzZetaEven₀ a (conj s) = conj (completedHurwitzZetaEven₀ a s) := by
  rw [completedHurwitzZetaEven₀, completedHurwitzZetaEven₀, map_div₀, map_ofNat,
    show conj s / 2 = conj (s / 2) by simp [map_ofNat]]
  congr 1
  exact (hurwitzEvenFEPair a).Λ₀_conj (fun _ _ ↦ by simp [hurwitzEvenFEPair])
    (by simp [hurwitzEvenFEPair]) (by simp [hurwitzEvenFEPair]) (by simp [hurwitzEvenFEPair]) _

/-- Conjugation symmetry for `completedHurwitzZetaEven`. -/
@[simp]
lemma completedHurwitzZetaEven_conj (a : UnitAddCircle) (s : ℂ) :
    completedHurwitzZetaEven a (conj s) = conj (completedHurwitzZetaEven a s) := by
  rw [completedHurwitzZetaEven, completedHurwitzZetaEven, map_div₀, map_ofNat,
    show conj s / 2 = conj (s / 2) by simp [map_ofNat]]
  congr 1
  exact (hurwitzEvenFEPair a).Λ_conj (fun _ _ ↦ by simp [hurwitzEvenFEPair])
    (by simp [hurwitzEvenFEPair]) (by simp [hurwitzEvenFEPair]) (by simp [hurwitzEvenFEPair]) _

/-- Conjugation symmetry for `completedCosZeta₀`. -/
@[simp]
lemma completedCosZeta₀_conj (a : UnitAddCircle) (s : ℂ) :
    completedCosZeta₀ a (conj s) = conj (completedCosZeta₀ a s) := by
  rw [completedCosZeta₀, completedCosZeta₀, map_div₀, map_ofNat,
    show conj s / 2 = conj (s / 2) by simp [map_ofNat]]
  congr 1
  exact (hurwitzEvenFEPair a).symm.Λ₀_conj (fun _ _ ↦ by simp [WeakFEPair.symm, hurwitzEvenFEPair])
    (by simp [WeakFEPair.symm, hurwitzEvenFEPair])
    (by simp [WeakFEPair.symm, hurwitzEvenFEPair])
    (by simp [WeakFEPair.symm, hurwitzEvenFEPair]) _

/-- Conjugation symmetry for `completedCosZeta`. -/
@[simp]
lemma completedCosZeta_conj (a : UnitAddCircle) (s : ℂ) :
    completedCosZeta a (conj s) = conj (completedCosZeta a s) := by
  rw [completedCosZeta, completedCosZeta, map_div₀, map_ofNat,
    show conj s / 2 = conj (s / 2) by simp [map_ofNat]]
  congr 1
  exact (hurwitzEvenFEPair a).symm.Λ_conj (fun _ _ ↦ by simp [WeakFEPair.symm, hurwitzEvenFEPair])
    (by simp [WeakFEPair.symm, hurwitzEvenFEPair])
    (by simp [WeakFEPair.symm, hurwitzEvenFEPair])
    (by simp [WeakFEPair.symm, hurwitzEvenFEPair]) _

/-- Conjugation symmetry for `hurwitzZetaEven`. -/
@[simp]
lemma hurwitzZetaEven_conj (a : UnitAddCircle) (s : ℂ) :
    hurwitzZetaEven a (conj s) = conj (hurwitzZetaEven a s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [map_zero, hurwitzZetaEven_apply_zero]
    split_ifs <;> simp [map_ofNat]
  · rw [hurwitzZetaEven_def_of_ne_or_ne (.inr ((map_ne_zero _).mpr hs)),
      hurwitzZetaEven_def_of_ne_or_ne (.inr hs), map_div₀, completedHurwitzZetaEven_conj,
      Gammaℝ_conj]

/-- Conjugation symmetry for `cosZeta`. -/
@[simp]
lemma cosZeta_conj (a : UnitAddCircle) (s : ℂ) :
    cosZeta a (conj s) = conj (cosZeta a s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [cosZeta_apply_zero, map_ofNat]
  · rw [cosZeta, Function.update_of_ne ((map_ne_zero _).mpr hs), Function.update_of_ne hs,
      map_div₀, completedCosZeta_conj, Gammaℝ_conj]

/-- Conjugation symmetry for `completedHurwitzZetaOdd`. -/
@[simp]
lemma completedHurwitzZetaOdd_conj (a : UnitAddCircle) (s : ℂ) :
    completedHurwitzZetaOdd a (conj s) = conj (completedHurwitzZetaOdd a s) := by
  rw [completedHurwitzZetaOdd, completedHurwitzZetaOdd, map_div₀, map_ofNat,
    show (conj s + 1) / 2 = conj ((s + 1) / 2) by simp [map_ofNat]]
  congr 1
  exact (hurwitzOddFEPair a).Λ_conj (fun _ _ ↦ by simp) (by simp) (by simp) (by simp) _

/-- Conjugation symmetry for `completedSinZeta`. -/
@[simp]
lemma completedSinZeta_conj (a : UnitAddCircle) (s : ℂ) :
    completedSinZeta a (conj s) = conj (completedSinZeta a s) := by
  rw [completedSinZeta, completedSinZeta, map_div₀, map_ofNat,
    show (conj s + 1) / 2 = conj ((s + 1) / 2) by simp [map_ofNat]]
  congr 1
  exact (hurwitzOddFEPair a).symm.Λ_conj (fun _ _ ↦ by simp [WeakFEPair.symm])
    (by simp [WeakFEPair.symm]) (by simp [WeakFEPair.symm]) (by simp [WeakFEPair.symm]) _

/-- Conjugation symmetry for `hurwitzZetaOdd`. -/
@[simp]
lemma hurwitzZetaOdd_conj (a : UnitAddCircle) (s : ℂ) :
    hurwitzZetaOdd a (conj s) = conj (hurwitzZetaOdd a s) := by
  rw [hurwitzZetaOdd, hurwitzZetaOdd, map_div₀, completedHurwitzZetaOdd_conj,
    show conj s + 1 = conj (s + 1) by simp, Gammaℝ_conj]

/-- Conjugation symmetry for `sinZeta`. -/
@[simp]
lemma sinZeta_conj (a : UnitAddCircle) (s : ℂ) :
    sinZeta a (conj s) = conj (sinZeta a s) := by
  rw [sinZeta, sinZeta, map_div₀, completedSinZeta_conj,
    show conj s + 1 = conj (s + 1) by simp, Gammaℝ_conj]

/-- Conjugation symmetry for `hurwitzZeta`. -/
@[simp]
lemma hurwitzZeta_conj (a : UnitAddCircle) (s : ℂ) :
    hurwitzZeta a (conj s) = conj (hurwitzZeta a s) := by
  simp [hurwitzZeta]

/-- Conjugation symmetry for `expZeta`. -/
@[simp]
lemma expZeta_conj (a : UnitAddCircle) (s : ℂ) :
    expZeta a (conj s) = conj (expZeta (-a) s) := by
  simp [expZeta, cosZeta_neg, sinZeta_neg]

end HurwitzZeta

namespace ZMod

private lemma natCast_cpow_neg_conj (N : ℕ) (s : ℂ) :
    (N : ℂ) ^ (-conj s) = conj ((N : ℂ) ^ (-s)) := by
  have h := conj_cpow (N : ℂ) (-conj s) (by rw [natCast_arg]; exact Real.pi_ne_zero.symm)
  simpa using h

/-- Conjugation symmetry for `ZMod.LFunction`. -/
lemma LFunction_conj {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (s : ℂ) :
    LFunction (conj ∘ Φ) (conj s) = conj (LFunction Φ s) := by
  simp [LFunction, natCast_cpow_neg_conj]

/-- Conjugation symmetry for `ZMod.completedLFunction`. -/
lemma completedLFunction_conj {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (s : ℂ) :
    completedLFunction (conj ∘ Φ) (conj s) = conj (completedLFunction Φ s) := by
  simp [completedLFunction, natCast_cpow_neg_conj]

/-- Conjugation symmetry for `ZMod.completedLFunction₀`. -/
lemma completedLFunction₀_conj {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (s : ℂ) :
    completedLFunction₀ (conj ∘ Φ) (conj s) = conj (completedLFunction₀ Φ s) := by
  simp [completedLFunction₀, natCast_cpow_neg_conj]

end ZMod

namespace DirichletCharacter

/-- Conjugation symmetry for the L-function of a Dirichlet character:
`L(χ⁻¹, conj s) = conj (L(χ, s))` for all `s : ℂ`. -/
@[simp]
theorem LFunction_inv_conj {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LFunction χ⁻¹ (conj s) = conj (LFunction χ s) := by
  have h : ⇑(χ⁻¹) = conj ∘ ⇑χ := funext fun j ↦ (MulChar.star_apply' χ j).symm
  rw [LFunction, LFunction, h, ZMod.LFunction_conj]

/-- Conjugation symmetry for the archimedean Gamma factor of a Dirichlet character. -/
@[simp]
lemma gammaFactor_conj {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    gammaFactor χ (conj s) = conj (gammaFactor χ s) := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def, hχ.gammaFactor_def, Gammaℝ_conj]
  · rw [hχ.gammaFactor_def, hχ.gammaFactor_def, show conj s + 1 = conj (s + 1) by simp,
      Gammaℝ_conj]

/-- Conjugation symmetry for the completed L-function of a Dirichlet character:
`Λ(χ⁻¹, conj s) = conj (Λ(χ, s))` for all `s : ℂ`. -/
@[simp]
theorem completedLFunction_inv_conj {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    completedLFunction χ⁻¹ (conj s) = conj (completedLFunction χ s) := by
  have h : ⇑(χ⁻¹) = conj ∘ ⇑χ := funext fun j ↦ (MulChar.star_apply' χ j).symm
  rw [completedLFunction, completedLFunction, h, ZMod.completedLFunction_conj]

end DirichletCharacter
