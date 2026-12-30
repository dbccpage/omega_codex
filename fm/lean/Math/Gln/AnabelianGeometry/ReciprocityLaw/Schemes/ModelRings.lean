import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

structure IsCurveRing (A : Subalgebra k F) : Prop where
  isDedekindDomain : IsDedekindDomain A
  finiteType : Algebra.FiniteType k A
  isFractionRing : IsFractionRing A F
  not_isField : ¬ IsField A

theorem isCurveRing_integralClosure [CharZero k] [Algebra.EssFiniteType k F]
    (hF : Algebra.trdeg k F = 1) [Algebra k[X] F] [IsScalarTower k k[X] F] [FaithfulSMul k[X] F] :
    IsCurveRing ((integralClosure k[X] F).restrictScalars k) := by
  have : Algebra.IsAlgebraic k[X] F := by
    have h := trdeg_add_eq k k[X] (A := F)
    rw [hF, Polynomial.trdeg_of_isDomain, add_comm] at h
    rw [← trdeg_eq_zero_iff, ← Cardinal.add_one_inj, h, zero_add]
  let _ := FractionRing.liftAlgebra k[X] F
  have : Algebra.IsAlgebraic (FractionRing k[X]) F :=
    .extendScalars (IsFractionRing.injective k[X] (FractionRing k[X]))
  have : Algebra.EssFiniteType k[X] F := .of_comp k _ _
  have : Algebra.EssFiniteType (FractionRing k[X]) F := .of_comp k[X] _ _
  have : Module.Finite (FractionRing k[X]) F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := IsIntegralClosure.finite k[X] (FractionRing k[X]) F (integralClosure k[X] F)
  have hA : Algebra.FiniteType k (integralClosure k[X] F) :=
    .trans (S := k[X]) inferInstance inferInstance
  refine ⟨integralClosure.isDedekindDomain k[X] (FractionRing k[X]) F, hA,
    integralClosure.isFractionRing_of_finite_extension (A := k[X]) (FractionRing k[X]) F,
    fun h ↦ Polynomial.not_isField k ?_⟩
  exact isField_of_isIntegral_of_isField (S := integralClosure k[X] F)
    (fun _ _ e ↦ FaithfulSMul.algebraMap_injective k[X] F congr(($e).1)) h

variable (k) in
def chartRing (t : F) : Subalgebra k F :=
  letI := (aeval (R := k) t).toAlgebra
  haveI := IsScalarTower.of_algHom (aeval (R := k) t)
  (integralClosure k[X] F).restrictScalars k

theorem mem_chartRing {t x : F} :
    x ∈ chartRing k t ↔ (aeval (R := k) t).toRingHom.IsIntegralElem x := Iff.rfl

variable (k) in
def coordinate (t : F) : chartRing k t :=
  ⟨t, mem_chartRing.2 ⟨X - C X, monic_X_sub_C _, by simp⟩⟩

theorem isIntegral_aeval_coordinate (t : F) :
    (aeval (R := k) (coordinate k t)).toRingHom.IsIntegral := by
  intro x
  obtain ⟨p, hp, h⟩ := mem_chartRing.1 x.2
  refine ⟨p, hp, Subtype.ext ((hom_eval₂ p _ (chartRing k t).val.toRingHom x).trans ?_)⟩
  have e : (chartRing k t).val.toRingHom.comp (aeval (R := k) (coordinate k t)).toRingHom =
      (aeval t).toRingHom := by
    ext <;> simp [coordinate]
  rw [e]
  exact h

theorem isCurveRing_chartRing [CharZero k] [Algebra.EssFiniteType k F]
    (hF : Algebra.trdeg k F = 1) {t : F} (ht : Transcendental k t) :
    IsCurveRing (chartRing k t) :=
  letI := (aeval (R := k) t).toAlgebra
  haveI := IsScalarTower.of_algHom (aeval (R := k) t)
  haveI := (faithfulSMul_iff_algebraMap_injective k[X] F).2 (transcendental_iff_injective.1 ht)
  isCurveRing_integralClosure hF

theorem exists_pow_mul_mem_chartRing {t s x : F} (h : t * s = 1) (hx : x ∈ chartRing k s) :
    ∃ n : ℕ, t ^ n * x ∈ chartRing k t := by
  obtain ⟨p, hp, hx⟩ := mem_chartRing.1 hx
  let _ := (aeval (R := k) t).toAlgebra
  have hX : algebraMap k[X] F X = t := aeval_X t
  have hu : IsUnit (algebraMap k[X] F X) := hX ▸ IsUnit.of_mul_eq_one s h
  let L := Localization.Away (X : k[X])
  let _ : Algebra L F := (IsLocalization.Away.lift X hu).toAlgebra
  have : IsScalarTower k[X] L F := .of_algebraMap_eq' (IsLocalization.Away.lift_comp X hu).symm
  let ψ : k[X] →+* L :=
    eval₂RingHom ((algebraMap k[X] L).comp C) (IsLocalization.Away.invSelf (X : k[X]))
  have hψ : (algebraMap L F).comp ψ = (aeval s).toRingHom := by
    ext c
    · simpa [ψ, ← IsScalarTower.algebraMap_apply] using
        show algebraMap k[X] F (C c) = algebraMap k F c from aeval_C t c
    · have e := congr(algebraMap L F $(IsLocalization.Away.mul_invSelf (S := L) (X : k[X])))
      rw [map_mul, map_one, ← IsScalarTower.algebraMap_apply, hX, ← h] at e
      simpa [ψ] using mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) e
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (X : k[X])) (Rₘ := L) x ⟨p.map ψ, hp.map ψ, by rwa [eval₂_map, hψ]⟩
  change IsIntegral k[X] ((X ^ n : k[X]) • x) at hn
  rw [Algebra.smul_def, map_pow, hX] at hn
  exact ⟨n, hn⟩

theorem isLocalization_chartRing {t s : F} (h : t * s = 1) {B : Subalgebra k F}
    (hB : chartRing k t ⊔ chartRing k s = B) :
    letI := (Subalgebra.inclusion (le_sup_left.trans hB.le)).toAlgebra
    IsLocalization.Away (coordinate k t) B := by
  let _ := (Subalgebra.inclusion (le_sup_left.trans hB.le)).toAlgebra
  have ht : t ∈ chartRing k t := (coordinate k t).2
  have key (x : F) (hx : x ∈ B) : ∃ n : ℕ, t ^ n * x ∈ chartRing k t := by
    rw [← hB, Algebra.sup_def] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim (fun hx ↦ ⟨0, by simpa using hx⟩) (exists_pow_mul_mem_chartRing h)
    | algebraMap c => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro hx hy
      refine ⟨m + n, ?_⟩
      convert add_mem (mul_mem (pow_mem ht n) hm) (mul_mem (pow_mem ht m) hn) using 1
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro hx hy
      exact ⟨m + n, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem hm hn⟩
  refine IsLocalization.Away.mk _
    (.of_mul_eq_one ⟨s, le_sup_right.trans hB.le (coordinate k s).2⟩ (Subtype.ext h))
    (fun x ↦ ?_) (fun a b e ↦ ⟨0, ?_⟩)
  · obtain ⟨n, hn⟩ := key x x.2
    exact ⟨n, ⟨_, hn⟩, Subtype.ext (mul_comm (x : F) (t ^ n))⟩
  · rw [Subalgebra.inclusion_injective (le_sup_left.trans hB.le) e]

open IsLocalRing in
theorem mem_valuationSubring_iff {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra A F]
    [IsFractionRing A F] {v : ValuationSubring F} (φ : A →+* v)
    (hφ : v.subtype.comp φ = algebraMap A F) (x : F) :
    x ∈ v ↔ ∃ a b, b ∉ (maximalIdeal v).comap φ ∧ x * algebraMap A F b = algebraMap A F a := by
  constructor
  · intro hx
    by_cases h0 : (maximalIdeal v).comap φ = ⊥
    · obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) x
      exact ⟨a, b, by simp [h0], e⟩
    obtain ⟨a, b, e | e⟩ :=
      IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq
        ⟨_, inferInstance, h0⟩ x
    · exact ⟨a, b, b.2, e⟩
    · refine ⟨b, a, fun ha ↦ b.2 ?_, e⟩
      rw [← hφ] at e
      have : ⟨x, hx⟩ * φ a = φ b := Subtype.ext e
      exact Ideal.mem_comap.2 (this ▸ Ideal.mul_mem_left _ _ ha)
  · rintro ⟨a, b, hb, e⟩
    obtain ⟨c, hc⟩ := (notMem_maximalIdeal.1 hb : IsUnit (φ b)).exists_right_inv
    rw [← hφ] at e
    have hc : (φ b : F) * c = 1 := congr(($hc).1)
    have e : x * φ b = φ a := e
    rw [← mul_one x, ← hc, ← mul_assoc, e]
    exact (φ a * c).2

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
