import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.PlacesUniqueness

noncomputable section
namespace PadicSections
namespace G
namespace TowerReductionEquivariant

open PadicSections.B PadicSections.V LayerPlaceReduction TowerPlaceReductionExists₂

theorem mv {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A] {l : ℕ}
    {S0 : Set (HPlace E F)} {Tb : Type} [Field Tb] (hAc : IsAlgClosed A)
    (halgA : Algebra.IsAlgebraic F A)
    (B : ValuationSubring (twT E F A l S0)) (r : B →+* Tb)
    (σ : towerGaloisGroup₂ E F A l S0) (τ : Tb ≃+* Tb)
    (hσ : ∀ b : B, ∃ h : σ b ∈ B, r ⟨σ b, h⟩ = τ (r b))
    (W : towerPlace E F A l S0) (V : ValuationSubring Tb) (h : Red B r W.1 V) :
    Red B r (TowerPlaceSmul σ W).1 (V.comap τ.symm.toRingHom) := by
  intro M hfd hgal hdeg hunr hle
  obtain ⟨f, hf, hreg, hr⟩ := h M hfd hgal hdeg hunr hle
  have : Algebra.IsAlgebraic F A := halgA
  have : Normal F A := by
    constructor
    intro x
    exact IsAlgClosed.splits _
  have : Normal F M := hgal.to_normal
  set ψ := σ.liftNormal A with hψdef
  have hψ : ∀ x : twT E F A l S0, ψ (x : A) = ((σ x : twT E F A l S0) : A) :=
    fun x => by simpa using σ.liftNormal_commutes A x
  set σE := ψ.restrictNormal M with hσEdef
  have hσE : ∀ y : M, ((σE y : M) : A) = ψ (y : A) := fun y => ψ.restrictNormal_commutes M y
  obtain ⟨hσf, hrσ⟩ := hσ f
  have hf' : (((σ f : twT E F A l S0) : A)) ∈ M := by
    rw [← hψ, ← hσE ⟨_, hf⟩]
    exact (σE ⟨_, hf⟩).2
  refine ⟨⟨σ f, hσf⟩, hf', ?_, ?_⟩
  · intro P hP hc hne
    have heq : (⟨_, hf'⟩ : M) = σE ⟨_, hf⟩ := Subtype.ext (by rw [hσE]; exact (hψ f).symm)
    rw [heq]
    have key := hreg (P.comap σE.toRingEquiv.toRingHom) ?_ ?_ ?_
    · exact key
    · intro h1
      apply hP
      ext y
      simp only [ValuationSubring.mem_top, iff_true]
      have : σE.symm y ∈ P.comap σE.toRingEquiv.toRingHom := by rw [h1]; trivial
      simpa using this
    · intro c
      change σE (algebraMap F M (algebraMap E F c)) ∈ P
      rw [AlgEquiv.commutes]
      exact hc c
    · intro h2
      apply hne
      ext y
      have e1 : y ∈ P ↔ σE.symm y ∈ P.comap σE.toRingEquiv.toRingHom := by
        change _ ↔ σE (σE.symm y) ∈ P
        rw [AlgEquiv.apply_symm_apply]
      rw [e1, h2]
      change (IntermediateField.inclusion hle (σE.symm y)) ∈ W.1 ↔
        σ.symm (IntermediateField.inclusion hle y) ∈ W.1
      have e2 : IntermediateField.inclusion hle (σE.symm y) =
          σ.symm (IntermediateField.inclusion hle y) := by
        have a1 : ψ (((IntermediateField.inclusion hle (σE.symm y) :
            twT E F A l S0)) : A) = (y : A) := by
          change ψ ((σE.symm y : M) : A) = _
          rw [← hσE, AlgEquiv.apply_symm_apply]
        have a2 : ψ (((σ.symm (IntermediateField.inclusion hle y) :
            twT E F A l S0)) : A) = (y : A) := by
          rw [hψ, AlgEquiv.apply_symm_apply]
          rfl
        apply Subtype.ext
        apply ψ.injective
        rw [a1, a2]
      rw [e2]
  · intro hmem
    apply hr
    change τ.symm (r ⟨σ f, hσf⟩) ∈ V at hmem
    rw [hrσ, RingEquiv.symm_apply_apply] at hmem
    exact hmem

end TowerReductionEquivariant
end G
end PadicSections
