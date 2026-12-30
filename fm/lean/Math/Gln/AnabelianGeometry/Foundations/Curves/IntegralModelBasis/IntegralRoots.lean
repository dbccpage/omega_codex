import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldLifts.PolynomialNormalization
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.IntegralityCriterion
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem isIntegral_closure_iff_forall_valuationSubring {F : Type} [Field F] {s : Set F} {a : F} :
    IsIntegral (Subring.closure s) a ↔ ∀ V : ValuationSubring F, s ⊆ V.toSubring → a ∈ V := by
  have h := iInf_valuationSubring_superset (K := F) (s := s)
  constructor
  · intro ha V hV
    have h1 : a ∈ (integralClosure (Subring.closure s) F).toSubring := ha
    rw [← h] at h1
    exact Subring.mem_iInf.1 h1 ⟨V, hV⟩
  · intro H
    have h1 : a ∈ ⨅ V : {V : ValuationSubring F // s ⊆ V.toSubring}, V.1.toSubring :=
      Subring.mem_iInf.2 fun V => H V.1 V.2
    rw [h] at h1
    exact h1

theorem isIntegral_of_monic_coeff_mem_range₂ {F R : Type} [Field F] [CommRing R] [Algebra R F] {p : Polynomial F} (hm : p.Monic)
    (hc : ∀ n, p.coeff n ∈ Set.range (algebraMap R F)) {a : F} (hpa : p.eval a = 0) : IsIntegral R a := by
  have hl : p ∈ Polynomial.lifts (algebraMap R F) := (Polynomial.lifts_iff_coeff_lifts _).2 hc
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hpa]⟩

theorem isIntegral_of_range_algebraMap_subset {F R₁ R₂ : Type} [Field F] [CommRing R₁] [CommRing R₂] [Algebra R₁ F] [Algebra R₂ F]
    (h : Set.range (algebraMap R₁ F) ⊆ Set.range (algebraMap R₂ F)) {a : F} (ha : IsIntegral R₁ a) :
    IsIntegral R₂ a := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine isIntegral_of_monic_coeff_mem_range₂ (p := p.map (algebraMap R₁ F)) (hp.map _) (fun n => ?_) (by rwa [Polynomial.eval_map])
  rw [Polynomial.coeff_map]; exact h ⟨_, rfl⟩

theorem valuation_eq_one_of_inv_mem₂ {F : Type} [Field F] {W : ValuationSubring F} {x : F} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) : W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1 (IsUnit.of_mul_eq_one (⟨x⁻¹, hx'⟩ : W) (Subtype.ext (mul_inv_cancel₀ h0)))

end PadicSections.G.LocalCurveModels
