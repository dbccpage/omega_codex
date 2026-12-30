import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MetabelianJets

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
def H2E (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) : Prop :=
  ∀ (e : E) (l l' : π.ker → ℤ_[p]), IsHom p ⊤ l → IsHom p ⊤ l' →
    AbsoluteGrothendieck.SecondMomentModules.om p a b (fun z : π.ker => l (MulAut.conjNormal e z)) (fun z : π.ker => l' (MulAut.conjNormal e z)) =
      ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) * AbsoluteGrothendieck.SecondMomentModules.om p a b l l'
def OvI (π : E →* Γ) (Γ3 : Subgroup (padicAbsGaloisGroup p)) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker) : Prop :=
  IsOpen (Γ3 : Set (padicAbsGaloisGroup p)) ∧ Γ3 ≤ Γ ∧ ∃ s : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3 →* E, Continuous s ∧
    (∀ σ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∧
    ∀ (σ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3) (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹
def HasHodgeTateSection (π : E →* Γ) : Prop :=
  ∃ (Γ3 : Subgroup (padicAbsGaloisGroup p)) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker), OvI p π Γ3 ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ
def HasHodgeTateSectionG1 (π : E →* Γ) : Prop :=
  ∃ (Γ3 : Subgroup (padicAbsGaloisGroup p)) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker), OvI p π Γ3 ρ ∧
    openSubgroupHomologyHodgeTate p (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ3) π.ker ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ
end

def LocalTheoremProPExtension : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b → H2E p π a b → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → HasHodgeTateSection p π →
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker) → CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g
def LocalTheoremProPExtensionAnyWeights : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b → H2E p π a b → HasHodgeTateSectionG1 p π →
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker) → CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g
def LocalConverseProPExtension : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b → CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g →
    H2E p π a b ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ HasHodgeTateSectionG1 p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker)

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct
