import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement

namespace AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isCurveE_of_extension_iso {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' F : Type} [Group E] [TopologicalSpace E]
    [Group E'] [TopologicalSpace E'] [Group F] [TopologicalSpace F]
    (ι : F →* E) (pr : E →* Γ) (ι' : F →* E') (pr' : E' →* Γ) (θ : E →* E')
    (hθc : Continuous θ) (hθb : Function.Bijective θ) (hι : ∀ f : F, θ (ι f) = ι' f)
    (hpr : ∀ e : E, pr' (θ e) = pr e) {n : ℕ} (x : Fin n → F) (g : ℕ)
    (h : IsCurveE p ι' pr' x g) : IsCurveE p ι pr x g := by
  obtain ⟨M, i1, i2, i3, i4, i5, b, S, π, a, ε, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14⟩ := h
  refine ⟨M, i1, i2, i3, i4, i5, b, S, π, a, ε, Φ.comp θ, h1, h2, h3, h4, h5, h6, h7,
    h8.comp hθb.1, ?_, ?_, ?_, ?_, h13, h14⟩
  · intro z
    exact (h9 z).preimage hθc
  · intro γ z
    simp only [MonoidHom.comp_apply, hι]
    exact h10 γ z
  · intro e z
    simp only [MonoidHom.comp_apply]
    rw [h11, hpr]
  · intro T hT
    obtain ⟨e', he'⟩ := h12 T hT
    obtain ⟨e, rfl⟩ := hθb.2 e'
    exact ⟨e, he'⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
