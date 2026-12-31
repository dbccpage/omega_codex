import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem not_valuation_algebraMap_lt_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂)
    {c : Ω} (hc : c ≠ 0) : ¬ V.1.valuation (algebraMap Ω C.F c) < 1 := by
  intro h
  have hu : IsUnit (⟨algebraMap Ω C.F c, V.2.1 c⟩ : V.1) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap Ω C.F c⁻¹, V.2.1 _⟩, Subtype.ext ?_⟩
    change algebraMap Ω C.F c * algebraMap Ω C.F c⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hm := (ValuationSubring.valuation_lt_one_iff V.1 ⟨algebraMap Ω C.F c, V.2.1 c⟩).2 h
  exact (IsLocalRing.mem_maximalIdeal _).1 hm hu

theorem Gp_antitone {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (h : L ≤ L') {V : C.CurvePlace₂} (hV : C.IsGenericPointOver L' V) : C.IsGenericPointOver L V := by
  intro f hf hfn ⟨hfV, a, haL, hv⟩
  by_cases hf' : f ∈ algebraMap Ω C.F '' (L' : Set Ω)
  · obtain ⟨c, _, rfl⟩ := hf'
    have hca : c - a ≠ 0 := by
      intro h0
      apply hfn
      exact ⟨c, by rw [sub_eq_zero.1 h0]; exact haL, rfl⟩
    apply not_valuation_algebraMap_lt_one C V hca
    rwa [map_sub]
  · exact hV f (FL_le_FL_of_le₂ C h hf) hf' ⟨hfV, a, h haL, hv⟩

theorem exists_regular_nonconstant_mem_baseFunctionField (hGn : PlaceDivisorTowerClause) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) :
    ∃ t ∈ C.F₀, t ∈ V.1 ∧ t ∉ Set.range (algebraMap Ω C.F) := by
  obtain ⟨t, ht0, htV, hu⟩ := (hGn p K k Ω hp hU C hC).1 V
  refine ⟨t, ht0, htV, ?_⟩
  rintro ⟨c, rfl⟩
  rw [← map_sub] at hu
  have hx0 : c - C.vl V (algebraMap Ω C.F c) = 0 := by
    by_contra hne
    exact not_valuation_algebraMap_lt_one C V hne hu.1
  obtain ⟨y, hy⟩ : ∃ y, y ∉ V.1 := by
    by_contra hh
    simp only [not_exists, not_not] at hh
    exact V.2.2 (eq_top_iff.2 fun y _ => hh y)
  have hy0 : y ≠ 0 := fun h => hy (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation y := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]
    exact hy
  have hlt : V.1.valuation y⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  have h2 := hu.2 _ hlt
  rw [hx0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at h2
  exact inv_ne_zero hy0 h2

theorem isAlgebraic_of_forall_mem_intermediateField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {L0 : IntermediateField K Ω} (E₁ : IntermediateField L0 Ω) (E₂ : IntermediateField K Ω)
    (h : ∀ x ∈ E₁, x ∈ E₂) {y : Ω} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y := by
  let f : E₁ →+* E₂ :=
    { toFun := fun x => ⟨x.1, h x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra E₁ E₂ := f.toAlgebra
  have : IsScalarTower E₁ E₂ Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hy.extendScalars (fun a b hab => Subtype.ext (by have h2 := congrArg Subtype.val hab; exact h2))

end PadicSections.G.ThetaVarieties
