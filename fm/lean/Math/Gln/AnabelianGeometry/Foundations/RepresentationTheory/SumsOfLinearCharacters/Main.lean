import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Induction

namespace PadicSections.G

theorem freeT1_holds : PadicSections.G.FreeT1 := by
  intro r n P _ _ hr hr2 hn hk d₁ d₂ ρ₁ ρ₂ ζ hζ hyp
  classical
  let σ₁ : P →* ((Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ)) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d₁)).toRingEquiv.toRingHom.toMonoidHom.comp
      ((Units.coeHom _).comp ρ₁)
  let σ₂ : P →* ((Fin d₂ → ℂ) →ₗ[ℂ] (Fin d₂ → ℂ)) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d₂)).toRingEquiv.toRingHom.toMonoidHom.comp
      ((Units.coeHom _).comp ρ₂)
  let th : P → ℂ := fun y =>
    (ρ₁ y : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (ρ₂ y : Matrix (Fin d₂) (Fin d₂) ℂ).trace
  have hth : ∀ y, th y = LinearMap.trace ℂ _ (σ₁ y) - LinearMap.trace ℂ _ (σ₂ y) := by
    intro y
    simp only [th, σ₁, σ₂, MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_ringEquiv]
    have e : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ), Matrix.toLinAlgEquiv' M = Matrix.toLin' M :=
      fun M => rfl
    rw [e, e, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
  obtain ⟨la, hla⟩ := PadicSections.G.FreeT1Ind.main_rep hr hr2 hn hζ (Fintype.card P) P rfl hk _ _
    σ₁ σ₂ th hth hyp
  exact ⟨la, fun y => hla y⟩

end PadicSections.G
