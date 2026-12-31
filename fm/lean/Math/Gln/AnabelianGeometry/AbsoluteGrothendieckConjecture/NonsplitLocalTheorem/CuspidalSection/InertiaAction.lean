import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.ActionAndMarking

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]

def isInertiaSectionConjugation (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) : Prop :=
  ∃ s : InertiaOfOpenSubgroup p G3 →* E, Continuous s ∧
    (∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∧
    ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹

theorem inertiaSection_action [IsTopologicalGroup E] (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p))
    (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) (hO : isInertiaSectionConjugation p π G3 ρ) : isJointlyContinuousAction p (InertiaOfOpenSubgroup p G3) π.ker ρ := by
  obtain ⟨s, hsc, -, hρ⟩ := hO
  show Continuous fun q : InertiaOfOpenSubgroup p G3 × π.ker => ρ q.1 q.2
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun q : InertiaOfOpenSubgroup p G3 × π.ker => ρ q.1 q.2) =
      fun q => s q.1 * (q.2 : E) * (s q.1)⁻¹ := by
    funext q; exact hρ q.1 q.2
  rw [this]
  exact ((hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (hsc.comp continuous_fst).inv

theorem inertiaSection_marked (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker)
    (hO : isInertiaSectionConjugation p π G3 ρ) {n : ℕ} (x : Fin n → π.ker) (hM : IsMarkedExtension p π x) : Marked p ρ x := by
  obtain ⟨s, -, hs, hρ⟩ := hO
  intro c
  obtain ⟨u, hu, hu1, hconj⟩ := hM c
  refine ⟨u, hu, hu1, fun σ => ?_⟩
  obtain ⟨t, ht⟩ := hconj (s σ)
  refine ⟨t, ?_⟩
  apply Subtype.ext
  rw [hρ σ (x c), ht, hs σ]
  rfl

theorem inertiaSection_eigenvector (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker)
    (s : InertiaOfOpenSubgroup p G3 →* E) (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (hρ : ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹)
    (U : Subgroup π.ker) (ψ : U → ℂ_[p]) (hψ : isContinuousHomToCp p U ψ) (k : ℤ) (W : Subgroup E)
    (hW : ∀ e ∈ W, ∀ (u : U) (y : π.ker), (y : E) = e * ((u : π.ker) : E) * e⁻¹ →
        ∃ hy : y ∈ U, ψ ⟨y, hy⟩ = AbsoluteGrothendieck.L0.chi p (π e) ^ k * (π e : padicAbsGaloisGroup p) • ψ u)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : ∀ σ : InertiaOfOpenSubgroup p G3, (σ : padicInertiaSubgroup p) ∈ H → s σ ∈ W) :
    isCyclotomicEigenHom p ρ U H k ψ := by
  refine ⟨hψ, fun σ hσ u hu => ?_⟩
  obtain ⟨hy, e⟩ := hW (s σ) (hH σ hσ) u (ρ σ (u : π.ker)) (hρ σ u)
  rw [hs σ, AbsoluteGrothendieck.CrossedProductExtension.InertiaSection.chi_zpow_eq_cyclotomicCharPow₂] at e
  exact e
end

end
end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
