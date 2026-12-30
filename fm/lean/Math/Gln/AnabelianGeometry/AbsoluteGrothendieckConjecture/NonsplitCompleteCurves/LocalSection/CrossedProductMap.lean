import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.CrossedProductOfSetSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.SetSection

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem lc_sec (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hsurj : Function.Surjective π) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (h3 : G3 ≤ Γ) (s0 : InertiaOfOpenSubgroup p G3 →* E) (hs0c : Continuous s0)
    (hs0 : ∀ σ : InertiaOfOpenSubgroup p G3, ((π (s0 σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) :
    ∃ s : Γ → E, Continuous s ∧ (∀ σ : Γ, π (s σ) = σ) ∧ ∀ (σ : G3) (hσ : (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p),
      s (Subgroup.inclusion h3 σ) = s0 ⟨⟨σ, hσ⟩, σ.2⟩ := by
  have := compactSpace_open_padicGalois_subgroup p Γ hΓ
  let C : Set Γ := {σ | (σ : padicAbsGaloisGroup p) ∈ G3 ∧ (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p}
  have hC : IsClosed C :=
    ((Subgroup.isClosed_of_isOpen G3 hG3).inter (padicInertiaSubgroup_closed p)).preimage continuous_subtype_val
  let j : C → InertiaOfOpenSubgroup p G3 := fun c => ⟨⟨((c : Γ) : padicAbsGaloisGroup p), c.2.2⟩, c.2.1⟩
  have hj : Continuous j := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _) _
  obtain ⟨s, h1, h2, h4⟩ := AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections.profinite_surjection_section E Γ π C (fun c => s0 (j c)) hπ hsurj hC (hs0c.comp hj)
    (fun c => Subtype.ext (hs0 (j c)))
  exact ⟨s, h1, h2, fun σ hσ => h4 ⟨Subgroup.inclusion h3 σ, σ.2, hσ⟩⟩

theorem lc_cross (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hsurj : Function.Surjective π) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (h3 : G3 ≤ Γ) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) (hO : isInertiaSectionConjugation p π G3 ρ) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (h : (GalHypS p (InertiaOfOpenSubgroup p G3) π.ker ρ ∧ SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) ∧ OnlyWeightsZeroOne p ρ)
    (hH : H2E p π a b) (hWE : KernelHomologyHodgeTateZeroOne p π) :
    ∃ (A : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Arith (lc_X p π hπ G3 ρ a b h)) (θ : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct A →* E),
      Continuous θ ∧ (∀ q : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct A, ((π (θ q) : Γ) : padicAbsGaloisGroup p) = (q.right : padicAbsGaloisGroup p)) ∧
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
  refine ⟨lc_A π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hH hWE,
    lc_θ π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hH hWE,
    lc_θ_cont π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hH hWE,
    fun q => congrArg Subtype.val (proj_crossedProductMap_eq_inclusion_right π hπ G3 ρ a b h hG3 h3 hΓ s hsc hs hs1 hsH hsρ hH hWE q),
    fun τ => ⟨s (Subgroup.inclusion h3 τ), congrArg Subtype.val (hs _), rfl⟩⟩
end

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
