import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

namespace PadicSections
namespace K

universe u

def SectionInvolutionGroupLemma : Prop := ∀ (F : Type u) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  (α ι : F ≃* F), Continuous α → Continuous ι → (∀ f, α (ι f) = ι (α f)) →
  (∀ f, f * ι f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 1) : Set F)) →
  (∀ f, f⁻¹ * α f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 1) : Set F)) →
  (∀ z : F, z ^ 2 ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F) →
    z ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F)) →
  ∀ f, f⁻¹ * α f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F)

def KernelOfReductionNormBound : Prop := ∀ (P : Type u) [AddCommGroup P] (J1 Jw : AddSubgroup P) (nrm : P → ℝ)
  (p N' : ℕ) (r pn : ℝ), 0 ≤ pn → pn ≤ r → r < 1 → 1 ≤ N' →
  (∀ a ∈ J1, 0 ≤ nrm a) →
  (∀ a ∈ J1, nrm (p • a) ≤ max (pn * nrm a) (nrm a ^ 2)) →
  (∀ a ∈ Jw, N' • a ∈ J1) → (∀ a ∈ Jw, a ∈ J1 → nrm a ≤ r) →
  ∀ a ∈ Jw, ∀ k : ℕ, nrm ((N' * p ^ k) • a) ≤ r ^ k

def KummerCocycleComparison : Prop := ∀ (Γ : Type u) [Group Γ] (P T : Type u) [AddCommGroup P]
  [AddCommGroup T] (ρP : Γ →* AddMonoid.End P) (ρT : Γ →* AddMonoid.End T) (β : T →+ P)
  (n N : ℕ) (θ : Γ → P) (κ κ' : Γ → T) (b b' C C' : P),
  (∀ g t, β (ρT g t) = ρP g (β t)) → (∀ t, β (n • t) = 0) → n • b = C → n • b' = C' →
  (∀ g, ρP g b - b = β (κ g) + θ g) → (∀ g, ρP g b' - b' = β (κ' g) + θ g) →
  (∃ x : T, ∀ g, ∃ t : T, N • (κ g - κ' g) = ρT g x - x + n • t) →
  ∃ y : P, (∀ g, ρP g y = y) ∧ N • (C - C') = n • y

end K
end PadicSections

end
