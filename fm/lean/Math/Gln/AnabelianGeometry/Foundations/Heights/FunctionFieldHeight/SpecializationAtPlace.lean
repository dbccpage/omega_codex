import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.ResidueMap

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem exists_specialization_at_place (hSp0 : RingHomExtendsToSpecialization) {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
    (F : IntermediateField k Ω) (hF : IsFunField k F) (V : HPlace k F) :
    ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ ∀ x : F, (x : Ω) ∈ s.w → x ∈ V.1 := by
  set φ : F →+* Ω := F.val.toRingHom with hφ
  have hinj : Function.Injective φ := φ.injective
  set R : Subring Ω := V.1.toSubring.map φ with hR
  let e : V.1.toSubring ≃+* R := V.1.toSubring.equivMapOfInjective φ hinj
  let τR : R →+* Ω := (PlaceResidueMap hF V).comp e.symm.toRingHom
  have hτe : ∀ u : V.1.toSubring, τR (e u) = PlaceResidueMap hF V u := by
    intro u
    simp [τR]
  have : IsAlgClosed (⊤ : Subfield Ω) := IsAlgClosed.of_ringEquiv Ω _ Subfield.topEquiv.symm
  obtain ⟨s, hs, -⟩ := hSp0 Ω R ⊤ τR inferInstance (fun _ => Subfield.mem_top _)
  have hsR : ∀ u : V.1.toSubring, s.SpecializesTo₂ (u : F) (PlaceResidueMap hF V u) := by
    intro u
    have := hs (e u)
    rw [hτe] at this
    exact this
  refine ⟨s, ?_, ?_⟩
  · rintro c ⟨d, rfl⟩
    have := hsR (((algebraMap k F).codRestrict V.1.toSubring V.2.1) d)
    rw [placeResidueMap_const] at this
    exact this
  · intro x hx
    by_contra hxV
    have hx0 : x ≠ 0 := fun h => hxV (h ▸ V.1.zero_mem)
    have hinv : x⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem x).resolve_left hxV
    have hlt : V.1.valuation x⁻¹ < 1 := by
      rcases lt_or_eq_of_le ((V.1.valuation_le_one_iff _).2 hinv) with h | h
      · exact h
      · exfalso
        have : V.1.valuation x = 1 := by
          rw [map_inv₀] at h; exact inv_eq_one.1 h
        exact hxV ((V.1.valuation_le_one_iff _).1 this.le)
    have hT := hsR ⟨x⁻¹, hinv⟩
    rw [placeResidueMap_zero hF V ⟨x⁻¹, hinv⟩ hlt] at hT
    obtain ⟨hw, hρ⟩ := hT
    have hunit : IsUnit (⟨((x⁻¹ : F) : Ω), hw⟩ : s.w) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨(x : Ω), hx⟩, ?_⟩
      apply Subtype.ext
      show ((x⁻¹ : F) : Ω) * (x : Ω) = 1
      rw [IntermediateField.coe_inv]
      exact inv_mul_cancel₀ (by simpa using hx0)
    have hu2 := hunit.map s.ρ
    simp only at hρ
    rw [hρ] at hu2
    exact not_isUnit_zero hu2

end PadicSections.G.ZarhinThetaJacobians
