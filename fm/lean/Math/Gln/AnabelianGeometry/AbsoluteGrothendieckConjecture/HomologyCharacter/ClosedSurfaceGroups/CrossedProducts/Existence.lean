import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.CrossedProductMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CrossedProducts.SetSection

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (g ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct
export _root_.AbsoluteGrothendieck.SurfaceGroupCrossedProduct (H2E)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc
export _root_.AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc (lc_X lc_sec)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProduct
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProduct


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem lc_cross (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hsurj : Function.Surjective π) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (h3 : G3 ≤ Γ) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) (hO : isInertiaSectionConjugation p π G3 ρ) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (h : (GalHypS p (InertiaOfOpenSubgroup p G3) π.ker ρ ∧ SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) ∧ OnlyWeightsZeroOne p ρ)
    (hWE : KernelHomologyHodgeTateZeroOne p π) :
    ∃ (A : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Arith (lc_X p π hπ G3 ρ a b h)) (θ : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProduct A →* E),
      Continuous θ ∧ (∀ q : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProduct A, ((π (θ q) : Γ) : padicAbsGaloisGroup p) = (q.right : padicAbsGaloisGroup p)) ∧
      ∀ τ : A.G1, ∃ e : E, ((π e : Γ) : padicAbsGaloisGroup p) = (τ : padicAbsGaloisGroup p) ∧ A.ρ1 τ = MulAut.conjNormal (H := π.ker) e := by
  obtain ⟨s0, hs0c, hs0, hρ⟩ := hO
  obtain ⟨s, hsc, hs, hsC⟩ := lc_sec p π hΓ hπ hsurj G3 hG3 h3 s0 hs0c hs0
  have hs1 : s 1 = 1 := (hsC 1 (padicInertiaSubgroup p).one_mem).trans (map_one s0)
  have hsH : ∀ σ τ : G3, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p →
      s (Subgroup.inclusion h3 σ * Subgroup.inclusion h3 τ) =
        s (Subgroup.inclusion h3 σ) * s (Subgroup.inclusion h3 τ) := by
    intro σ τ hσ hτ
    rw [hsC σ hσ, hsC τ hτ, ← map_mul s0]
    exact hsC (σ * τ) ((padicInertiaSubgroup p).mul_mem hσ hτ)
  have hsρ : ∀ (τ : InertiaOfOpenSubgroup p G3) (σ : G3), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) →
      ∀ f : π.ker, ((ρ τ f : π.ker) : E) =
        s (Subgroup.inclusion h3 σ) * f * (s (Subgroup.inclusion h3 σ))⁻¹ := by
    intro τ σ e f
    have hσ : (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p := e ▸ (τ : padicInertiaSubgroup p).2
    have e2 : (⟨⟨σ, hσ⟩, σ.2⟩ : InertiaOfOpenSubgroup p G3) = τ := Subtype.ext (Subtype.ext e)
    rw [hsC σ hσ, e2]
    exact hρ τ f
  refine ⟨lc_A π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE,
    lc_θ π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE,
    lc_θ_cont π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE,
    fun q => congrArg Subtype.val (proj_crossedProductMap_eq_inclusion_right₂ π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE q),
    fun τ => ⟨s (Subgroup.inclusion h3 τ), congrArg Subtype.val (hs _), rfl⟩⟩
end

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc
