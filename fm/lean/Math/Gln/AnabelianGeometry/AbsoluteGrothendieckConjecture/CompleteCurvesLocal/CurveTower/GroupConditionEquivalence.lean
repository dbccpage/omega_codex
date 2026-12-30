import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightFreeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.GroupTheory.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
open AbsoluteGrothendieck.L0 (NoStableNoncuspidalProcyclic)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem NS1_of_conj_equivariant {G1 G3 : Subgroup (padicAbsGaloisGroup p)} {F E : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [T2Space F] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {ρ1 : G1 →* MulAut F}
    {ρ3 : G3 →* MulAut E} (φ : E ≃* F) (hφ : Continuous φ) (hle : G3 ≤ G1)
    (hc : ∀ (τ : G3) (σ : G1), (τ : padicAbsGaloisGroup p) = σ → ∃ u : F, ∀ y : E, φ (ρ3 τ y) = u * ρ1 σ (φ y) * u⁻¹)
    (h : NoStableNoncuspidalProcyclic p ρ3 (nil E)) : NoStableNoncuspidalProcyclic p ρ1 (nil F) := by
  have hψ : Continuous φ.symm := (hφ.homeoOfEquivCompactToT2 (f := φ.toEquiv)).symm.continuous
  rintro c hm - ⟨H, hH, h1⟩
  obtain ⟨c, rfl⟩ := φ.surjective c
  refine h c ((maxProcyclic_map_iff φ hφ hψ c).1 hm) (fun ⟨i, _⟩ => i.elim0) ⟨H, hH, fun τ hτ => ?_⟩
  obtain ⟨u, hu⟩ := hc τ ⟨τ, hle τ.2⟩ rfl
  rw [← conjProcyclic_map_iff φ hφ hψ, hu]
  exact conjProcyclic_trans (h1 ⟨τ, hle τ.2⟩ hτ) ⟨u, rfl⟩

theorem smoothCurveGroupNoNode_of_points (hC : N.CurveStatement p) (hT : N.TowerProperty p) (hN : N.NodalStatement p) (hK : N.CoreStatement₂ p)
    (hP : ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → N.Pts1 A) : N.SmoothCurveGroupNoNode p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g hg ha hX
  obtain ⟨X, A, φ, T, i, hφ, hle, hc, hM, hE, hg'⟩ := hC hp G1 H0 F ρ1 ρ g hg ha hX
  refine NS1_of_conj_equivariant φ hφ hle hc ?_
  by_contra hn
  obtain ⟨T', V, h1, h2, h3⟩ := hN X A hn
  have hD : T.D = ⊤ := eq_top_iff.2 fun d _ => show _ ∈ T.E from hE ▸ Subgroup.mem_top _
  exact hK X A T' V (hP X A hM)
    ⟨T, hT X A T hE hg', show IsOpen (T.D : Set X.F) by rw [hD]; exact isOpen_univ⟩ h2 h3 h1

theorem completeCurveCharacterisation_of_noNode (hI : EquivalenceWithoutWeights p) (hN : N.SmoothCurveGroupNoNode p) : N.CompleteCurveCharacterisation p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b hP hS hA
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => (hI hp G1 H0 F ρ1 ρ g a b hP hS hA h4).1 ⟨h1, h2, h3⟩, fun h => ?_⟩
  have h4 := hN hp G1 H0 F ρ1 ρ g hS.1 hA h
  obtain ⟨h1, h2, h3⟩ := (hI hp G1 H0 F ρ1 ρ g a b hP hS hA h4).2 h
  exact ⟨h1, h2, h3, h4⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
