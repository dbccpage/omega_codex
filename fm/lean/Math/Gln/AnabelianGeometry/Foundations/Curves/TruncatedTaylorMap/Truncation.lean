import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RootRationality
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (hc : C.HasLaurentCoefficients)
  {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t)
include hc ht

def LaurentCoeffAsLinearMap (j : ℤ) : C.F →ₗ[Ω] Ω where
  toFun := C.cf V t j
  map_add' f f' := by have := (hc V t ht).2.1 j 1 f f'; simpa using this
  map_smul' b f := by
    have := (hc V t ht).2.1 j b f 0
    rw [add_zero, Cv.laurentCoeff_zero hc ht, add_zero] at this
    simpa using this

theorem laurentCoeff_uniformizer_pow (a : ℕ) (j : ℤ) : C.cf V t j (t ^ a) = if j = -(a : ℤ) then 1 else 0 := by
  have ht0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have htne : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hexp : C.IsExp V t (t ^ a) (fun i => if i = -(a : ℤ) then 1 else 0) := by
    refine ⟨-(a : ℤ), fun i hi => if_neg (by omega), fun N => ?_⟩
    by_cases haN : (a : ℤ) ≤ N
    · have hs : ∑ i ∈ Finset.Icc (-(N : ℤ)) (-(a : ℤ)),
          algebraMap Ω C.F (if i = -(a : ℤ) then 1 else 0) * t ^ (-i) = t ^ a := by
        rw [Finset.sum_eq_single (-(a : ℤ))]
        · simp
        · intro b _ hb; rw [if_neg hb, map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩) h
      rw [hs, sub_self, map_zero]; exact zero_le
    · have hs : Finset.Icc (-(N : ℤ)) (-(a : ℤ)) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hs, Finset.sum_empty, sub_zero, map_pow]
      rw [← zpow_natCast]
      exact (valuation_unif_zpow_le_iff₄ ht _ _).2 (by omega)
  rw [Cv.laurentCoeff_eq_of_isExp hc ht hexp]

theorem polar_laurentCoeff_eq_zero_of_mem (f : C.F) (hf : f ∈ V.1) (j : ℤ) (hj : 0 < j) : C.cf V t j f = 0 := by
  have h1 : V.1.valuation f ≤ V.1.valuation t ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hf
  exact ((hc V t ht).2.2.1 f 0).mp h1 j hj

def TaylorTruncation (M : ℕ) (f : C.F) : C.F :=
  ∑ n ∈ Finset.range (M + 1), algebraMap Ω C.F (C.cf V t (-(n : ℤ)) f) * t ^ n

omit hc ht in
theorem taylorTruncation_def (M : ℕ) (f : C.F) : TaylorTruncation (C := C) (V := V) (t := t) M f =
    ∑ n ∈ Finset.range (M + 1), algebraMap Ω C.F (C.cf V t (-(n : ℤ)) f) * t ^ n := rfl

theorem laurentCoeff_taylorTruncation (M : ℕ) (f : C.F) (hf : f ∈ V.1) (j : ℤ) (hj : -(M : ℤ) ≤ j) :
    C.cf V t j (TaylorTruncation (V := V) (t := t) M f) = C.cf V t j f := by
  rw [TaylorTruncation]
  have := map_sum (LaurentCoeffAsLinearMap hc ht j) (fun n : ℕ => algebraMap Ω C.F (C.cf V t (-(n : ℤ)) f) * t ^ n)
    (Finset.range (M + 1))
  simp only [LaurentCoeffAsLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [this]
  have e : ∀ n : ℕ, C.cf V t j (algebraMap Ω C.F (C.cf V t (-(n : ℤ)) f) * t ^ n) =
      C.cf V t (-(n : ℤ)) f * (if j = -(n : ℤ) then 1 else 0) := by
    intro n
    rw [← Algebra.smul_def]
    have h1 := (LaurentCoeffAsLinearMap hc ht j).map_smul (C.cf V t (-(n : ℤ)) f) (t ^ n)
    simp only [LaurentCoeffAsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at h1
    rw [h1, laurentCoeff_uniformizer_pow hc ht]
  simp_rw [e]
  by_cases hj0 : 0 < j
  · rw [polar_laurentCoeff_eq_zero_of_mem hc ht f hf j hj0]
    exact Finset.sum_eq_zero fun n _ => by rw [if_neg (by omega), mul_zero]
  · rw [Finset.sum_eq_single (-j).toNat]
    · have : j = -((-j).toNat : ℤ) := by omega
      rw [if_pos this, mul_one, ← this]
    · intro b _ hb; rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem valuation_sub_taylorTruncation (M : ℕ) (f : C.F) (hf : f ∈ V.1) :
    V.1.valuation (f - TaylorTruncation (V := V) (t := t) M f) ≤ V.1.valuation t ^ (-(-((M : ℤ) + 1))) := by
  rw [(hc V t ht).2.2.1]
  intro j hj
  have := (LaurentCoeffAsLinearMap hc ht j).map_sub f (TaylorTruncation (V := V) (t := t) M f)
  simp only [LaurentCoeffAsLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [this, laurentCoeff_taylorTruncation hc ht M f hf j (by omega), sub_self]

end

end PadicSections.G
