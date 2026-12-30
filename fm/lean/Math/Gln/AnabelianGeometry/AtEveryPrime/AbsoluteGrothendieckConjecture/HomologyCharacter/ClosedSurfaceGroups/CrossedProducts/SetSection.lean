import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CrossedProducts.SetSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.InertiaHypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Conclusion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CrossedProducts.Basic

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (g x ρ)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc
export _root_.AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc (lc_X_atEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
variable (π : E →* Γ) (hπ : Continuous π) (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) {g : ℕ}
  (a b : Fin g → (⊤ : Subgroup π.ker))
  (h : (SurfaceGroupGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p G3) π.ker ρ ∧ SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) ∧ OnlyWeightsZeroOne p ρ)
  (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (h3 : G3 ≤ Γ)
  (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (s : Γ → E) (hsc : Continuous s) (hs : ∀ σ : Γ, π (s σ) = σ)
  (hs1 : s 1 = 1)
  (hsH : ∀ σ τ : G3, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p →
    s (Subgroup.inclusion h3 σ * Subgroup.inclusion h3 τ) =
      s (Subgroup.inclusion h3 σ) * s (Subgroup.inclusion h3 τ))
  (hsρ : ∀ (τ : InertiaOfOpenSubgroup p G3) (σ : G3), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) →
    ∀ f : π.ker, ((ρ τ f : π.ker) : E) = s (Subgroup.inclusion h3 σ) * f * (s (Subgroup.inclusion h3 σ))⁻¹)
  (hWE : KernelHomologyHodgeTateZeroOne p π)

def lc_A_atEveryPrime : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime (lc_X_atEveryPrime p π hπ G3 ρ a b h) where
  G1 := G3
  G1_open := hG3
  ρ1 := fun σ => rdR π s (Subgroup.inclusion h3 σ)
  co := fun σ τ => sectionFactorSystem π s hs (Subgroup.inclusion h3 σ) (Subgroup.inclusion h3 τ)
  cont := (continuous_sectionConj hsc).comp (((continuous_galois_subgroup_inclusion h3).comp continuous_fst).prodMk continuous_snd)
  co_cont := (continuous_sectionFactorSystem hs hsc).comp
    (((continuous_galois_subgroup_inclusion h3).comp continuous_fst).prodMk ((continuous_galois_subgroup_inclusion h3).comp continuous_snd))
  ρ_mul := fun σ τ y => sectionConj_sectionConj hs (Subgroup.inclusion h3 σ) (Subgroup.inclusion h3 τ) y
  co_co := fun σ τ υ => sectionFactorSystem_cocycle hs (Subgroup.inclusion h3 σ) (Subgroup.inclusion h3 τ) (Subgroup.inclusion h3 υ)
  co_one_left := fun τ => sectionFactorSystem_one_left hs hs1 (Subgroup.inclusion h3 τ)
  co_one_right := fun τ => sectionFactorSystem_one_right hs hs1 (Subgroup.inclusion h3 τ)
  co_in := fun σ τ hσ hτ => Subtype.ext (by
    rw [sectionFactorSystem_val, hsH σ τ hσ hτ]
    exact mul_inv_cancel _)
  mem := fun _ => Iff.rfl
  res := fun τ σ e => MulEquiv.ext fun f => Subtype.ext (by
    rw [coe_sectionConj]
    exact (hsρ τ σ e f).symm)
  ht := fun V hV φ hφ => by
    refine Submodule.span_mono ?_ (sectionConj_hodgeTate hΓ hs hsc hs1 hWE V hV φ hφ)
    rintro ψ ⟨hψ, k, U, hU, hk⟩
    exact ⟨hψ, k, U, hU, fun σ hσ u => hk (Subgroup.inclusion h3 σ) hσ u⟩

def lc_θ_atEveryPrime : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProductAtEveryPrime (lc_A_atEveryPrime π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE) →* E :=
  MonoidHom.mk' (fun q => Subtype.val (p := fun x => x ∈ π.ker) q.left * s (Subgroup.inclusion h3 q.right))
    (fun x y => by
      obtain ⟨f, σ⟩ := x
      obtain ⟨f', τ⟩ := y
      change π.ker at f f'
      change G3 at σ τ
      show ((f * rdR π s (Subgroup.inclusion h3 σ) f' *
        sectionFactorSystem π s hs (Subgroup.inclusion h3 σ) (Subgroup.inclusion h3 τ) : π.ker) : E) *
          s (Subgroup.inclusion h3 σ * Subgroup.inclusion h3 τ) =
        (f : E) * s (Subgroup.inclusion h3 σ) * ((f' : E) * s (Subgroup.inclusion h3 τ))
      simp only [Subgroup.coe_mul, coe_sectionConj, sectionFactorSystem_val]
      group)

theorem lc_θ_cont_atEveryPrime : Continuous (lc_θ_atEveryPrime π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE) :=
  (continuous_subtype_val.comp (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProductAtEveryPrime.continuous_left (A := (lc_A_atEveryPrime π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE)))).mul
    (hsc.comp ((continuous_galois_subgroup_inclusion h3).comp (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProductAtEveryPrime.continuous_right (A := (lc_A_atEveryPrime π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE)))))

theorem proj_crossedProductMap_eq_inclusion_right₂_atEveryPrime (q : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProductAtEveryPrime (lc_A_atEveryPrime π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE)) :
    π (lc_θ_atEveryPrime π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hWE q) = Subgroup.inclusion h3 q.right := by
  obtain ⟨f, σ⟩ := q
  change π.ker at f
  change G3 at σ
  show π ((f : E) * s (Subgroup.inclusion h3 σ)) = Subgroup.inclusion h3 σ
  have hf : π (f : E) = 1 := f.2
  rw [map_mul, hf, one_mul, hs]

end

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc
