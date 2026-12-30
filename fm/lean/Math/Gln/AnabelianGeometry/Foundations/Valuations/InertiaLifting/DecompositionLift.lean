import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.Conjugacy

namespace PadicSections
namespace G

theorem exists_algEquiv_mem_iff_of_comap_eq (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic L Ω] (w₁ w₂ : ValuationSubring Ω)
    (h : w₁.comap (algebraMap L Ω) = w₂.comap (algebraMap L Ω)) :
    ∃ ρ : Ω ≃ₐ[L] Ω, ∀ a, ρ a ∈ w₂ ↔ a ∈ w₁ := by
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  let e : Ω ≃ₐ[L] HE.Cl L := IsAlgClosure.equiv L Ω (AlgebraicClosure L)
  let v₁ : ValuationSubring (HE.Cl L) := w₁.comap e.symm.toAlgHom.toRingHom
  let v₂ : ValuationSubring (HE.Cl L) := w₂.comap e.symm.toAlgHom.toRingHom
  have hv : v₁.comap (algebraMap L (HE.Cl L)) = v₂.comap (algebraMap L (HE.Cl L)) := by
    ext x
    have hx := SetLike.ext_iff.mp h x
    simp only [ValuationSubring.mem_comap] at hx ⊢
    simp only [v₁, v₂, ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgEquiv.coe_toAlgHom, AlgEquiv.commutes]
    exact hx
  obtain ⟨σ, hσ⟩ := valuationRingConjugacy_holds L v₁ v₂ hv
  refine ⟨e.trans (σ.trans e.symm), fun a => ?_⟩
  have h1 := hσ (e a)
  simp only [v₁, v₂, ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h1
  simpa [AlgEquiv.trans_apply] using h1

theorem exists_decomposition_lift (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] (w : ValuationSubring Ω) (L : IntermediateField K Ω)
    (τ : L ≃ₐ[K] L) (hτ : ∀ a : L, ((τ a : L) : Ω) ∈ w ↔ (a : Ω) ∈ w) :
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ a, σ a ∈ w ↔ a ∈ w) ∧ ∀ x : L, σ x = ((τ x : L) : Ω) := by
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := K) L
  let f : L →ₐ[K] Ω := L.val.comp τ.toAlgHom
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := K) (L := L) (M := Ω)
    (E := Ω) f
  have hφx : ∀ x : L, φ x = ((τ x : L) : Ω) := by
    intro x
    exact DFunLike.congr_fun hφ x
  let σ₀ : Ω ≃ₐ[K] Ω := AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  have hσ₀ : ∀ a, σ₀ a = φ a := fun a => rfl
  let w' : ValuationSubring Ω := w.comap σ₀.toAlgHom.toRingHom
  have hc : w.comap (algebraMap L Ω) = w'.comap (algebraMap L Ω) := by
    ext x
    simp only [w', ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgEquiv.coe_toAlgHom, hσ₀]
    have : algebraMap L Ω x = (x : Ω) := rfl
    rw [this, hφx, hτ]
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_mem_iff_of_comap_eq L Ω w w' hc
  refine ⟨(ρ.restrictScalars K).trans σ₀, fun a => ?_, fun x => ?_⟩
  · have := hρ a
    simp only [w', ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgEquiv.coe_toAlgHom] at this
    simpa [AlgEquiv.trans_apply] using this
  · have hx : ρ (x : Ω) = x := ρ.commutes x
    simp only [AlgEquiv.trans_apply, AlgEquiv.coe_restrictScalars, hx, hσ₀, hφx]

end G
end PadicSections
