import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.HodgeTate

namespace AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (hπ : Continuous π)
  (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker)
  (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x) (hW : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p ρ) (hG : AbsoluteGrothendieck.L0.Good p ρ)
  (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (s : Γ → E) (hsc : Continuous s) (hs : ∀ σ, π (s σ) = σ)
  (hs1 : s 1 = 1)
  (hsH : ∀ σ τ : Γ, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → s (σ * τ) = s σ * s τ)
  (hsρ : ∀ (τ : InertiaOfOpenSubgroup p Γ) (σ : Γ), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) →
    ∀ f : π.ker, ((ρ τ f : π.ker) : E) = s σ * f * (s σ)⁻¹)
  (hME : IsMarkedExtension p π x) (hWE : KernelHomologyHodgeTateZeroOne p π)

def rdA : AbsoluteGrothendieck.CrossedProductExtension.L0.Arith (rdX p π hπ ρ g n α β x hM hW hG) where
  G1 := Γ
  G1_open := hΓ
  ρ1 := rdR π s
  co := sectionFactorSystem π s hs
  cont := continuous_sectionConj hsc
  co_cont := continuous_sectionFactorSystem hs hsc
  ρ_mul := sectionConj_sectionConj hs
  co_co := sectionFactorSystem_cocycle hs
  co_one_left := sectionFactorSystem_one_left hs hs1
  co_one_right := sectionFactorSystem_one_right hs hs1
  co_in := sectionFactorSystem_eq_one_of_mem_inertia hs hsH
  mem := fun _ => Iff.rfl
  res := fun τ σ h => MulEquiv.ext fun f => Subtype.ext (by
    rw [coe_sectionConj]
    exact (hsρ τ σ h f).symm)
  marked := sectionConj_marked hs x hME
  ht := sectionConj_hodgeTate hΓ hs hsc hs1 hWE

theorem sectionCrossedProduct_action : (rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE).ρ1 = rdR π s := rfl

theorem sectionCrossedProduct_factorSystem : (rdA π hπ ρ g n α β x hM hW hG hΓ s hsc hs hs1 hsH hsρ hME hWE).co = sectionFactorSystem π s hs := rfl

end
end AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
