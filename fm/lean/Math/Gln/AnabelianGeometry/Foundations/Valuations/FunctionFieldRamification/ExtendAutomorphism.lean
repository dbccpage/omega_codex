import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.Conjugacy

noncomputable section

namespace PadicSections
namespace G

theorem exists_algEquiv_conj_valuationSubring_of_comap_eq {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic L Ω] (w₁ w₂ : ValuationSubring Ω)
    (h : w₁.comap (algebraMap L Ω) = w₂.comap (algebraMap L Ω)) :
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ a, σ a ∈ w₂ ↔ a ∈ w₁ := by
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  let e : Ω ≃ₐ[L] HE.Cl L := IsAlgClosure.equiv L Ω (AlgebraicClosure L)
  let u₁ := w₁.comap (e.symm : HE.Cl L →+* Ω)
  let u₂ := w₂.comap (e.symm : HE.Cl L →+* Ω)
  have hu : u₁.comap (algebraMap L (HE.Cl L)) = u₂.comap (algebraMap L (HE.Cl L)) := by
    ext c
    simp only [u₁, u₂, ValuationSubring.mem_comap]
    change e.symm (algebraMap L (HE.Cl L) c) ∈ w₁ ↔ e.symm (algebraMap L (HE.Cl L) c) ∈ w₂
    rw [AlgEquiv.commutes]
    have := congrArg (fun V => c ∈ V) h
    simpa only [ValuationSubring.mem_comap, eq_iff_iff] using this
  obtain ⟨g, hg⟩ := valuationRingConjugacy_holds L u₁ u₂ hu
  refine ⟨e.trans (g.trans e.symm), fun a => ?_⟩
  have h1 := hg (e a)
  simp only [u₁, u₂, ValuationSubring.mem_comap] at h1
  change e.symm (g (e a)) ∈ w₂ ↔ e.symm (e a) ∈ w₁ at h1
  rw [AlgEquiv.symm_apply_apply] at h1
  exact h1

theorem exists_algEquiv_stabilizing_extending_normal {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] (w : ValuationSubring Ω) (L : IntermediateField K Ω) [Normal K L]
    (τ : L ≃ₐ[K] L) (hτ : ∀ a : L, ((τ a : L) : Ω) ∈ w ↔ (a : Ω) ∈ w) :
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ a, σ a ∈ w ↔ a ∈ w) ∧ ∀ x : L, σ x = ((τ x : L) : Ω) := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := K) L
  let σ₀ : Ω ≃ₐ[K] Ω := τ.liftNormal Ω
  have hσ₀ : ∀ x : L, σ₀ x = ((τ x : L) : Ω) := fun x => τ.liftNormal_commutes Ω x
  have hσ₀s : ∀ x : L, σ₀.symm x = ((τ.symm x : L) : Ω) := by
    intro x
    rw [AlgEquiv.symm_apply_eq, hσ₀, AlgEquiv.apply_symm_apply]
  let w' := w.comap (σ₀.symm : Ω →+* Ω)
  have hc : w'.comap (algebraMap L Ω) = w.comap (algebraMap L Ω) := by
    ext x
    simp only [w', ValuationSubring.mem_comap]
    change σ₀.symm (x : Ω) ∈ w ↔ (x : Ω) ∈ w
    rw [hσ₀s]
    have := hτ (τ.symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_conj_valuationSubring_of_comap_eq w' w hc
  refine ⟨σ₀.trans (ρ.restrictScalars K), fun a => ?_, fun x => ?_⟩
  · change ρ (σ₀ a) ∈ w ↔ a ∈ w
    rw [hρ]
    simp only [w', ValuationSubring.mem_comap]
    change σ₀.symm (σ₀ a) ∈ w ↔ a ∈ w
    rw [AlgEquiv.symm_apply_apply]
  · change ρ (σ₀ x) = _
    rw [hσ₀]
    exact ρ.commutes (τ x)

end G
end PadicSections
