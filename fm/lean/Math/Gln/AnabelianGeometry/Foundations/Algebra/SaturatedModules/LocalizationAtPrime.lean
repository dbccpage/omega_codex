import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.PrimitivePolynomials
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.FlatnessCriterion

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

def PrimeComplP (hX : X.IsFrobeniusLevelData) : Submonoid X.A where
  carrier := {s | s ∉ X.pA}
  one_mem' := by
    show (1 : X.A) ∉ X.pA
    rw [mem_pA_iff_red_eq_zero X hX, map_one]
    exact one_ne_zero
  mul_mem' := by
    intro a b ha hb hab
    rcases (isPrime_ideal_of_isFrobeniusLevelData X hX).mem_or_mem hab with h | h
    · exact ha h
    · exact hb h

abbrev LocalizationAtP (hX : X.IsFrobeniusLevelData) : Type := Localization (X.PrimeComplP hX)

example (hX : X.IsFrobeniusLevelData) : Algebra X.Wk (X.LocalizationAtP hX) := inferInstance
example (hX : X.IsFrobeniusLevelData) : IsScalarTower X.Wk X.A (X.LocalizationAtP hX) := inferInstance

theorem primeComplP_le_nonZeroDivisors (hX : X.IsFrobeniusLevelData) : X.PrimeComplP hX ≤ nonZeroDivisors X.A := by
  intro s hs
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro a ha
    exact eq_zero_of_mul_eq_zero_of_not_mem_pA X hX s hs a ha
  · intro a ha
    exact eq_zero_of_mul_eq_zero_of_not_mem_pA X hX s hs a (by rw [mul_comm]; exact ha)

theorem algebraMap_localizationAtP_injective (hX : X.IsFrobeniusLevelData) :
    Function.Injective (algebraMap X.A (X.LocalizationAtP hX)) :=
  IsLocalization.injective _ (primeComplP_le_nonZeroDivisors X hX)

theorem localization_exists_eq_smul_of_pow_smul_eq_zero (hX : X.IsFrobeniusLevelData) (i : ℕ) (x : X.LocalizationAtP hX) (hx : X.pk ^ i • x = 0) :
    ∃ x', x = X.pk ^ (X.κ - i) • x' := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (X.PrimeComplP hX) x
  simp only at hx ⊢
  rw [← IsScalarTower.algebraMap_smul X.A (X.pk ^ i), IsLocalization.smul_mk',
    IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨m, hm⟩, hm'⟩ := hx
  have h1 : X.pk ^ i • (m * a) = 0 := by
    rw [Algebra.smul_def, ← hm']
    ring
  obtain ⟨c, hc⟩ := exists_eq_smul_of_pow_smul_eq_zero X hX i _ h1
  refine ⟨IsLocalization.mk' _ c (⟨m, hm⟩ * s), ?_⟩
  rw [← IsScalarTower.algebraMap_smul X.A (X.pk ^ (X.κ - i)), IsLocalization.smul_mk',
    IsLocalization.mk'_eq_iff_eq, Submonoid.coe_mul]
  rw [Algebra.smul_def] at hc
  simp only
  rw [← hc]
  ring

theorem isUnit_of_not_mem_span_pk (hX : X.IsFrobeniusLevelData) (b : X.Wk) (hb : b ∉ Ideal.span {X.pk}) : IsUnit b := by
  rw [← maximalIdeal_eq_span_of_isFrobeniusLevelData X hX] at hb
  by_contra h
  exact hb ((IsLocalRing.mem_maximalIdeal b).mpr h)

theorem flat_localizationAtP (hX : X.IsFrobeniusLevelData) : Module.Flat X.Wk (X.LocalizationAtP hX) :=
  FlatnessCriterion.flat_of_pow_smul_eq_zero_divisible X.pk X.κ (pow_level_eq_zero_of_isFrobeniusLevelData X hX) (isUnit_of_not_mem_span_pk X hX) (localization_exists_eq_smul_of_pow_smul_eq_zero X hX)

theorem isUnit_red_primeComplP (hX : X.IsFrobeniusLevelData) (s : X.PrimeComplP hX) : IsUnit (X.red s) :=
  isUnit_iff_ne_zero.mpr (fun h => s.2 ((mem_pA_iff_red_eq_zero X hX _).mpr h))

def LocalizationReduction (hX : X.IsFrobeniusLevelData) : X.LocalizationAtP hX →+* X.K := IsLocalization.lift (isUnit_red_primeComplP X hX)

theorem localizationReduction_alg (hX : X.IsFrobeniusLevelData) (a : X.A) :
    X.LocalizationReduction hX (algebraMap X.A (X.LocalizationAtP hX) a) = X.red a :=
  IsLocalization.lift_eq _ _

theorem localizationReduction_mk (hX : X.IsFrobeniusLevelData) (a : X.A) (s : X.PrimeComplP hX) :
    X.LocalizationReduction hX (IsLocalization.mk' (X.LocalizationAtP hX) a s) = X.red a / X.red s := by
  have hs : X.red s ≠ 0 := (isUnit_red_primeComplP X hX s).ne_zero
  rw [eq_div_iff hs]
  have := congrArg (X.LocalizationReduction hX) (IsLocalization.mk'_spec (X.LocalizationAtP hX) a s)
  rw [map_mul, localizationReduction_alg, localizationReduction_alg] at this
  exact this

theorem localizationReduction_algebraMap_Wk (hX : X.IsFrobeniusLevelData) (c : X.Wk) :
    X.LocalizationReduction hX (algebraMap X.Wk (X.LocalizationAtP hX) c) =
      algebraMap X.k X.K (IsLocalRing.residue X.Wk c) := by
  rw [IsScalarTower.algebraMap_apply X.Wk X.A, localizationReduction_alg, reduction_algebraMap_eq_residue X hX]

theorem mem_span_p_iff_localizationReduction_eq_zero (hX : X.IsFrobeniusLevelData) (x : X.LocalizationAtP hX) :
    x ∈ Ideal.span {algebraMap X.Wk (X.LocalizationAtP hX) X.pk} ↔ X.LocalizationReduction hX x = 0 := by
  have hpk : IsLocalRing.residue X.Wk X.pk = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq_span_of_isFrobeniusLevelData X hX]
    exact Ideal.mem_span_singleton_self _
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, localizationReduction_algebraMap_Wk, hpk, map_zero, mul_zero]
  · intro hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (X.PrimeComplP hX) x
    simp only at hx ⊢
    rw [localizationReduction_mk, div_eq_zero_iff] at hx
    have ha : X.red a = 0 := hx.resolve_right (isUnit_red_primeComplP X hX s).ne_zero
    obtain ⟨a', rfl⟩ := (mem_pIdeal_iff_exists_mul X a).mp ((mem_pA_iff_red_eq_zero X hX a).mpr ha)
    rw [Ideal.mem_span_singleton']
    refine ⟨IsLocalization.mk' _ a' s, ?_⟩
    rw [mul_comm, IsScalarTower.algebraMap_apply X.Wk X.A, ← IsLocalization.mul_mk'_eq_mk'_of_mul]

theorem isMaximal_span_p_localizationAtP (hX : X.IsFrobeniusLevelData) :
    (Ideal.span {algebraMap X.Wk (X.LocalizationAtP hX) X.pk}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · rw [mem_span_p_iff_localizationReduction_eq_zero, map_one]
    exact one_ne_zero
  · intro J x hle hx hxJ
    rw [mem_span_p_iff_localizationReduction_eq_zero] at hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (X.PrimeComplP hX) x
    simp only at hx hxJ
    rw [localizationReduction_mk] at hx
    have ha : a ∈ X.PrimeComplP hX := by
      intro h
      apply hx
      rw [(mem_pA_iff_red_eq_zero X hX a).mp h, zero_div]
    have := J.mul_mem_right (IsLocalization.mk' (X.LocalizationAtP hX) (s : X.A) ⟨a, ha⟩) hxJ
    rwa [IsLocalization.mk'_mul_mk'_eq_one'] at this

end FrobeniusLevelData
end Hzk
end G
end PadicSections
