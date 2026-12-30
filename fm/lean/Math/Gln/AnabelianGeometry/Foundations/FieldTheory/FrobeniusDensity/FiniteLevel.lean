import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusDensity.ConstantExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusDensity.SeparableFixedElement

noncomputable section

namespace PadicSections.G.DensityFiniteLevel

open HE PadicSections.G.FiniteConstantSubfields

variable {ka K : Type} [Field ka] [Fintype ka] [Field K] [Algebra ka K]

theorem finite_level (E : IntermediateField K (Cl K)) (g : GK K) (b : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hb : ∀ x ∈ E, x ∈ km ka K m → g x = x ^ (Fintype.card ka ^ b)) :
    ∃ σ : GK K, (∀ x ∈ E, σ x = g x) ∧ ∀ y ∈ km ka K m, σ y = y ^ (Fintype.card ka ^ b) := by
  haveI := finite_constantExtension (ka := ka) (K := K) hm
  set L := km ka K m with hL
  haveI : FiniteDimensional ka L := Module.Finite.of_finite
  let hr : GK K → (L ≃ₐ[ka] L) := fun h => (h.restrictScalars ka).restrictNormal L
  have hhr : ∀ (h : GK K) (y : L), ((hr h y : L) : Cl K) = h y := fun h y =>
    AlgEquiv.restrictNormal_commutes (h.restrictScalars ka) L y
  let H' : Subgroup (L ≃ₐ[ka] L) :=
    { carrier := {τ | ∃ h ∈ E.fixingSubgroup, ∀ y : L, ((τ y : L) : Cl K) = h y}
      mul_mem' := by
        rintro τ1 τ2 ⟨h1, hh1, e1⟩ ⟨h2, hh2, e2⟩
        refine ⟨h1 * h2, E.fixingSubgroup.mul_mem hh1 hh2, fun y => ?_⟩
        show ((τ1 (τ2 y) : L) : Cl K) = h1 (h2 y)
        rw [e1, e2]
      one_mem' := ⟨1, E.fixingSubgroup.one_mem, fun y => rfl⟩
      inv_mem' := by
        rintro τ ⟨h, hh, e⟩
        refine ⟨h⁻¹, E.fixingSubgroup.inv_mem hh, fun y => ?_⟩
        have h1 := e (τ⁻¹ y)
        have h2 : τ (τ⁻¹ y) = y := AlgEquiv.apply_symm_apply τ y
        rw [h2] at h1
        show ((τ⁻¹ y : L) : Cl K) = h.symm y
        rw [h1]
        exact (h.symm_apply_apply _).symm }
  let ψ : L ≃ₐ[ka] L := hr g.symm * (FiniteField.frobeniusAlgEquivOfAlgebraic ka L) ^ b
  have hψ : ∀ y : L, ((ψ y : L) : Cl K) = g.symm ((y : Cl K) ^ (Fintype.card ka ^ b)) := by
    intro y
    show ((hr g.symm (((FiniteField.frobeniusAlgEquivOfAlgebraic ka L) ^ b) y) : L) : Cl K) = _
    rw [hhr, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
    rfl
  have hψmem : ψ ∈ H' := by
    rw [← IntermediateField.fixingSubgroup_fixedField H']
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rw [IntermediateField.mem_fixedField_iff] at hy
    have hfixC : ∀ h ∈ E.fixingSubgroup, h (y : Cl K) = y := by
      intro h hh
      have := hy (hr h) ⟨h, hh, fun z => hhr h z⟩
      rw [← hhr, this]
    have hsepL : IsSeparable ka y := Algebra.IsSeparable.isSeparable ka y
    have hsepC : IsSeparable ka (y : Cl K) := by
      unfold IsSeparable
      rw [← IntermediateField.minpoly_eq]
      exact hsepL
    have hsepE : IsSeparable E (y : Cl K) := (hsepC.tower_top K).tower_top E
    have hyE : (y : Cl K) ∈ E := PadicSections.G.SeparableFixedElement.mem_of_fixed E hsepE hfixC
    have hg := hb _ hyE y.2
    apply Subtype.ext
    rw [hψ, ← hg]
    exact g.symm_apply_apply _
  obtain ⟨h, hh, eh⟩ := hψmem
  refine ⟨g * h, fun x hx => ?_, fun y hy => ?_⟩
  · show g (h x) = g x
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).mp hh x hx]
  · show g (h y) = _
    have := eh ⟨y, hy⟩
    rw [hψ] at this
    rw [← this]
    exact g.apply_symm_apply _

end PadicSections.G.DensityFiniteLevel
