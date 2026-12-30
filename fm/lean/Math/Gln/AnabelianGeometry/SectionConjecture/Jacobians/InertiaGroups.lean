import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac.Local
open scoped Pointwise IntermediateField

theorem exists_centre {B Ω : Type} [CommRing B] [Field Ω] (w : ValuationSubring Ω) (f : B →+* Ω) (h : ∀ x, f x ∈ w) :
    ∃ P : Ideal B, P.IsPrime ∧ (∀ x, x ∈ P ↔ w.valuation (f x) < 1) ∧ ∀ x, x ∉ P ↔ w.valuation (f x) = 1 := by
  have e (x : B) : x ∈ (IsLocalRing.maximalIdeal w).comap (f.codRestrict w h) ↔ w.valuation (f x) < 1 :=
    w.valuation_lt_one_iff ⟨f x, h x⟩
  refine ⟨_, inferInstance, e, fun x => ?_⟩
  rw [e, not_lt]
  exact ⟨fun k => le_antisymm ((w.valuation_le_one_iff _).2 (h x)) k, fun k => k.ge⟩

variable {R K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Field Ω] [Algebra R K] [IsFractionRing R K] [Algebra K Ω]
  [Algebra R Ω] [IsScalarTower R K Ω] {w : ValuationSubring Ω} (hw : ∀ a : K, algebraMap K Ω a ∈ w ↔ a ∈ (algebraMap R K).range)
include hw

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem mem_of_isIntegral {x : Ω} (hx : IsIntegral R x) : x ∈ w := by
  let : Algebra R w := ((algebraMap R Ω).codRestrict w fun r => by
    rw [IsScalarTower.algebraMap_apply R K]; exact (hw _).2 ⟨r, rfl⟩).toAlgebra
  have : IsScalarTower R w Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := Ω)).1 hx.tower_top
  exact y.2

theorem lt_one_iff (r : R) : w.valuation (algebraMap R Ω r) < 1 ↔ r ∈ IsLocalRing.maximalIdeal R := by
  obtain ⟨P, hP, h₁, h₂⟩ := exists_centre w (algebraMap R Ω) fun x => mem_of_isIntegral hw isIntegral_algebraMap
  refine ⟨fun h => IsLocalRing.le_maximalIdeal hP.ne_top ((h₁ r).2 h), fun h => (h₁ r).1 ?_⟩
  by_contra hr
  have h0 : algebraMap R K r ≠ 0 := fun e => hr (by rw [IsFractionRing.to_map_eq_zero_iff.1 e]; exact P.zero_mem)
  obtain ⟨s, hs⟩ := (hw (algebraMap R K r)⁻¹).1 (by
    rw [← w.valuation_le_one_iff, map_inv₀, map_inv₀, ← IsScalarTower.algebraMap_apply, (h₂ r).1 hr, inv_one])
  exact h (IsUnit.of_mul_eq_one s (IsFractionRing.injective R K (by rw [map_mul, hs, mul_inv_cancel₀ h0, map_one])))

theorem exists_div [Algebra.IsSeparable K Ω] {a : Ω} (ha : a ∈ w) : ∃ b s : integralClosure R Ω, w.valuation s = 1 ∧ a * s = b := by
  have : FiniteDimensional K K⟮a⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsSeparable.isIntegral K a)
  have : IsDedekindDomain (integralClosure R K⟮a⟯) := integralClosure.isDedekindDomain R K K⟮a⟯
  have : IsFractionRing (integralClosure R K⟮a⟯) K⟮a⟯ := integralClosure.isFractionRing_of_finite_extension K K⟮a⟯
  have : IsScalarTower R K⟮a⟯ Ω := .of_algebraMap_eq fun _ => rfl
  let i : integralClosure R K⟮a⟯ →ₐ[R] integralClosure R Ω := (IsScalarTower.toAlgHom R K⟮a⟯ Ω).mapIntegralClosure
  let f : integralClosure R K⟮a⟯ →+* Ω := (algebraMap (integralClosure R Ω) Ω).comp i
  have hf (x) : f x ∈ w := mem_of_isIntegral hw (i x).2
  obtain ⟨P, hP, h₁, h₂⟩ := exists_centre w f hf
  obtain ⟨x, y, hy, e⟩ := IsFractionRing.div_surjective (A := integralClosure R K⟮a⟯) (IntermediateField.AdjoinSimple.gen K a)
  have y0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have y1 : f y ≠ 0 := fun h => y0 (Subtype.ext (Subtype.ext h))
  have e₁ : a * f y = f x := by
    have e₀ : f x / f y = a := (map_div₀ (algebraMap K⟮a⟯ Ω) _ _).symm.trans (congrArg (algebraMap K⟮a⟯ Ω) e)
    exact ((div_eq_iff y1).1 e₀).symm
  suffices ∃ b s, s ∉ P ∧ x * s = y * b by
    obtain ⟨b, s, hs, h⟩ := this
    refine ⟨i b, i s, (h₂ s).1 hs, mul_left_cancel₀ y1 ?_⟩
    change f y * (a * f s) = f y * f b
    rw [← map_mul, ← h, map_mul, ← e₁]; ring
  by_cases hyP : y ∉ P
  · exact ⟨x, y, hyP, mul_comm _ _⟩
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ (P := P) (fun h => hyP fun k => y0 (by simpa [h] using k)) _
  have inj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime P) x) (algebraMap _ _ y)
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj P.primeCompl c
  rcases hc with hc | hc
  · have h : x * b = y * s := inj (by rw [map_mul, map_mul, ← hb, ← hc, mul_assoc])
    refine ⟨s, b, fun hbP => s.2 ?_, h⟩
    have h' : f s = a * f b := mul_left_cancel₀ y1 (by rw [← map_mul, ← h, map_mul, ← e₁]; ring)
    change s.1 ∈ P
    rw [h₁, h', map_mul]
    exact (mul_le_of_le_one_left' ((w.valuation_le_one_iff a).2 ha)).trans_lt ((h₁ b).1 hbP)
  · exact ⟨b, s, s.2, inj (by rw [map_mul, map_mul, ← hb, ← hc, mul_assoc])⟩

theorem exists_conj [IsGalois K Ω] (P : Ideal (integralClosure R Ω)) [P.IsPrime] (hP : P.under R = IsLocalRing.maximalIdeal R) (σ : Gal(Ω/K))
    (hσ : ∀ x, σ • x - x ∈ P) : ∃ g : Gal(Ω/K), ∀ a ∈ w, w.valuation ((g * σ * g⁻¹) a - a) < 1 := by
  let : TopologicalSpace (integralClosure R Ω) := ⊥
  have : DiscreteTopology (integralClosure R Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/K) (integralClosure R Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := K) x.1 using 2
    ext g
    exact Subtype.ext_iff
  have : Algebra.IsInvariant R (integralClosure R Ω) Gal(Ω/K) := ⟨fun x hx => by
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x.1).2 fun g => congrArg Subtype.val (hx g)
    obtain ⟨r, rfl⟩ := (hw k).1 (hk ▸ mem_of_isIntegral hw x.2)
    exact ⟨r, Subtype.ext ((IsScalarTower.algebraMap_apply R K Ω r).trans hk)⟩⟩
  have hm (x : integralClosure R Ω) : x.1 ∈ w := mem_of_isIntegral hw x.2
  obtain ⟨Q, hQ, h₁, h₂⟩ := exists_centre w (algebraMap (integralClosure R Ω) Ω) hm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := R) (G := Gal(Ω/K)) P Q (by
    ext r
    rw [hP, ← lt_one_iff hw]
    exact (h₁ (algebraMap R _ r)).symm)
  refine ⟨g, fun a ha => ?_⟩
  generalize ht : g * σ * g⁻¹ = t
  have hτ (x : integralClosure R Ω) : t • x - x ∈ Q := by
    have := Ideal.smul_mem_pointwise_smul g _ P (hσ (g⁻¹ • x))
    rwa [← hg, smul_sub, smul_inv_smul, smul_smul, smul_smul, ht] at this
  obtain ⟨b, s, hs, e⟩ := exists_div hw ha
  have hs' : w.valuation (t s) = 1 := (h₂ (t • s)).1 fun h => (h₂ s).2 hs (by simpa using Q.sub_mem h (hτ s))
  have e' : t a * t s = t b := by rw [← map_mul, e]
  have k : w.valuation ((t b - b) * s - b * (t s - s)) < 1 := (h₁ _).1 (Q.sub_mem (Q.mul_mem_right s (hτ b)) (Q.mul_mem_left b (hτ s)))
  rwa [show (t b - b) * s - b * (t s - s) = (t a - a) * s * t s by rw [← e', ← e]; ring, map_mul, map_mul, hs, hs', mul_one, mul_one] at k

end SectionsAndComplements.Jac.Local
