import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalTheoremUnconditional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.SurfaceGroupCrossedProduct AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CrossedProductHasTower : Prop := ∀ (X : Base p) (A : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Arith X), NoStableMaximalProcyclicClass p X.ρ →
    ∃ T : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.Pre A, T.Tower
def CrossedProductTowerPoints : Prop := ∀ (X : Base p) (A : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Arith X), NoStableMaximalProcyclicClass p X.ρ → AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.Pts A

variable {p}
theorem genusZero_condition_of_noStableProcyclicClass (X : Base p) (h : NoStableMaximalProcyclicClass p X.ρ) : ClosedSurfaceClasses.L0.HasUniformSymmetricWeights p X := by
  obtain ⟨-, ⟨s, -, h1, -, -, h2⟩, -⟩ := SenWeightsSurfaceGroups.weightTheoremNoStableClass_holds p X.H0 X.F X.ρ X.g X.α X.β X.hyp.1 X.hyp.2.1 X.hyp.2.2 h
  exact ⟨s, h2, h1⟩

theorem x_loc (hT : CrossedProductHasTower p) (hPt : CrossedProductTowerPoints p) (hp : p ≠ 2) (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* Γ) (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker)) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    (hπ : Continuous π) (hsurj : Function.Surjective π) (hP : ProP p π.ker) (hS : SurfSys p ⊤ g a b)
    (hH : SurfaceGroupCrossedProduct.H2E p π a b) (hWE : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) (hNS : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker)) :
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ3 : G3 →* MulAut π.ker), SmoothCurveNoNode.Sct π (MulEquiv.refl π.ker) ρ3 ∧
      IsCurve1 p ρ3 (Fin.elim0 : Fin 0 → π.ker) g := by
  obtain ⟨ρ, hO, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have h := lc_hyp p hp π Γ hΓ hπ hP hS hH hWE ρ hO
  have hN := noStableProcyclicClass_of_inertia_action p hp π hΓ hπ hsurj hP hS hH hWE hNS Γ le_rfl ρ hO
  obtain ⟨A, θ, hθ, hθπ, hA⟩ := lc_cross p π hΓ hπ hsurj Γ hΓ le_rfl ρ hO a b h hH hWE
  obtain ⟨T, hTw⟩ := hT _ A hN
  obtain ⟨G3, s0, hG3, hs0c, hs0⟩ := surfaceGroupCrossedProduct_Sec p _ A T
  let s : G3 →* E := θ.comp s0
  have hsc : Continuous s := hθ.comp hs0c
  have hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ := fun σ => (hθπ (s0 σ)).trans (hs0 σ)
  let ρ3 : G3 →* MulAut π.ker := MulAut.conjNormal.comp s
  have hρ3 : ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹ :=
    fun σ v => MulAut.conjNormal_apply _ _
  have hO3 : isInertiaSectionConjugation p π G3 (ρ3.comp (inertiaInclusion p G3)) :=
    ⟨s.comp (inertiaInclusion p G3), hsc.comp (continuous_subgroupInclusion p G3), fun τ => hs _, fun τ v => MulAut.conjNormal_apply _ _⟩
  obtain ⟨⟨k1, -, -⟩, k5⟩ := lc_hyp p hp π G3 hG3 hπ hP hS hH hWE _ hO3
  have hx := Ext_conj_section p π G3 hG3 s hsc hs (Fin.elim0 : Fin 0 → π.ker) (fun c => c.elim0)
  have k3 : AbsoluteGrothendieck.CurveSurfaceGroup.Act p ρ3 (ρ3.comp (inertiaInclusion p G3)) := ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  have k4 : AbsoluteGrothendieck.ClosedSurfaceTowers.H2G p ρ3 a b := fun σ l l' hl hl' => by
    have k := hH (s σ) l l' hl hl'
    rw [hs σ] at k
    exact k
  obtain ⟨m1, m2⟩ := surfaceGroupCrossedProduct_Trf p _ _ A (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_arith k1 hS k3 k4 k5) (MulEquiv.refl π.ker) continuous_id
    ⟨⊤, isOpen_univ, fun τ τ' _ e => by
      obtain ⟨x, hx1, hx2⟩ := hA τ
      have hπe : π x = π (s τ') := Subtype.ext (hx1.trans ((hs τ').trans e).symm)
      let u : π.ker := ⟨x * (s τ')⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hπe, mul_inv_cancel]⟩
      have hu : (u : E) = x * (s τ')⁻¹ := rfl
      have key : ∀ y : π.ker, MulAut.conjNormal (H := π.ker) x y = u * ρ3 τ' y * u⁻¹ := fun y => by
        apply Subtype.ext
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ3 τ' y, hu, MulAut.conjNormal_apply]
        group
      refine ⟨u, fun y => ?_⟩
      rw [hx2]
      exact key y⟩
  obtain ⟨T', hT'⟩ := m1 T hTw
  exact ⟨G3, ρ3, ⟨hG3, continuous_id, s, hsc, hs, hρ3⟩,
    AbsoluteGrothendieck.ClosedSurfaceTowers.closedSurfaceTowers_End p _ (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_arith k1 hS k3 k4 k5)
      ⟨T', hT', AbsoluteGrothendieck.UnramifiedTowerOpen.unramifiedTowerOpen_Op p _ _ T' hT'⟩ (m2 (hPt _ A hN))⟩

theorem localTheoremNonsplitExtension_of_towers (hT : CrossedProductHasTower p) (hPt : CrossedProductTowerPoints p) : LocalTheoremForExtension p := by
  intro hp Γ E _ _ _ _ _ _ π g a b a1 a2 a3 a4 a5
  refine ⟨fun ⟨a6, a7, a8⟩ => ?_, fun h => ?_⟩
  · obtain ⟨G3, ρ3, b1, b2⟩ := x_loc hT hPt hp Γ E π g a b a1 a2 a3 a4 a5 a6 a7 a8
    exact nonsplit_descent_holds p hp Γ E π g G3 ρ3 a1 a2 a3 a4 a5.1 b1 b2
  · obtain ⟨h1, h2, -, h3⟩ := localConverseProPExtension_holds p hp Γ E π g a b a1 a2 a3 a4 a5 h
    exact ⟨h1, h2, h3⟩

theorem localTheoremClosedSurfaceGroup_of_nonsplit (h : LocalTheoremForExtension p) : LocalTheoremClosedSurfaceGroup p :=
  ProfiniteSurfaceLocalTheorem.ChainOfTowers.profiniteLocalCriterion_of_theorem_of_converse p _
    (ProfiniteSurfaceLocalTheorem.p2_of_top0 p _ fun hp Γ E _ _ _ _ _ _ π g a b a1 a2 a3 a4 a5 a6 a7 =>
      (h hp Γ E π g a b a1 a2 a3 a4 a5).1 ⟨a6, a7⟩)
    (ProfiniteSurfaceLocalTheorem.converse_of_proPLocalConverse p _ fun hp Γ E _ _ _ _ _ _ π g a b a1 a2 a3 a4 a5 a6 =>
      (h hp Γ E π g a b a1 a2 a3 a4 a5).2 a6)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
