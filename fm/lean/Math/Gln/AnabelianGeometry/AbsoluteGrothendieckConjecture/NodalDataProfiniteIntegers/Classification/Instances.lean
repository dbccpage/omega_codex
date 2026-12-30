import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodalInstances.MarkedExtensionsWithNode
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.GeneratorAtInfinity

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse.In (lineCurveNatPoints in_u lineCurveNatPoints_par lineCurveNatPoints_valid_genus_zero in_sh in_v1 in_v2 oneVertex_nodalShape_valid twoVertex_nodalShape_valid)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem in_inst : ExistsCompleteCurveInstance p := by
  intro Γ k n S h θ hg hθ
  let f : GraphFlag k n → ℕ := fun b => (Fintype.equivFin (GraphFlag k n) b).1
  have hf : Function.Injective f := Fin.val_injective.comp (Fintype.equivFin _).injective
  refine ⟨⟨fun v => lineCurveNatPoints Γ fun b : S.Fa v => f b.1, h, fun _ b => in_u (f b.1 : Qb p), θ⟩,
    ⟨fun v => ?_, fun e => ⟨lineCurveNatPoints_par Γ _ _, lineCurveNatPoints_par Γ _ _, hθ e⟩⟩, rfl, rfl⟩
  rw [hg]
  exact lineCurveNatPoints_valid_genus_zero Γ (hf.comp Subtype.val_injective)

theorem in_eps : ∃ ε : ℕ+ → Qb p, IsCompatiblePrimitiveRootSystem₃ ε := ThricePuncturedLine.exists_compatible_rootsOfUnity ℚ_[p]

theorem in_edge (hEx : ProfiniteNodalDatumRealised p) (hp : p ≠ 2)
    (Γ : Subgroup (padicAbsGaloisGroup p)) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {n r g : ℕ} (vx : GraphFlag 1 n → Fin (r + 1))
    (hS : (in_sh r vx).IsStableConnectedWithLeg) (hg : g + r = 1) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (x : Fin n → π.ker),
      MarkedSurfaceExtensionHypotheses p π α β x ∧ ¬ WeightAndNoNodeAtSmallLevels p π x ∧ ∃ G : CuspidalGraphOfGroups π.ker 1 n, Nod p π x g G ∧ Can p π x G := by
  obtain ⟨ε, hε⟩ := in_eps p
  obtain ⟨δ, hδ, -⟩ := in_inst p Γ 1 n (in_sh r vx) (fun _ => 1) (fun _ _ => 0) (fun _ => rfl)
    fun _ => ⟨continuous_const, fun _ _ => by rw [mul_zero, add_zero]⟩
  obtain ⟨E, i1, i2, i3, i4, i5, i6, π, g', α, β, x, A, -, h1, h2, h3, -⟩ := hEx hp Γ 1 n _ δ ε hΓ hS hδ hε
  have h4 : (∑ _v : Fin (r + 1), 0) + 1 = g' + r := h2.2.2.1
  rw [Finset.sum_const_zero] at h4
  obtain rfl : g' = g := by omega
  refine ⟨E, i1, i2, i3, i4, i5, i6, π, α, β, x, h1, fun h => ?_, A.gr, h2, h3⟩
  obtain ⟨U, -, hU, hW⟩ := h ⊤ isOpen_univ
  have h5 := ((h3 U hU).2 _).2 ⟨0, 1, rfl⟩
  rw [ProfiniteNodalTheorem.noNodeLevelHasNoEdge_holds p (LevelTreeComparison.levelTrees_holds p) hp Γ E π g' n α β x U h1 hU hW] at h5
  exact h5

theorem in_instN (hEx : ProfiniteNodalDatumRealised p) : NodalInstance p := by
  intro hp Γ g n hΓ h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact in_edge p hEx hp Γ hΓ in_v1 oneVertex_nodalShape_valid rfl
  · exact in_edge p hEx hp Γ hΓ in_v2 twoVertex_nodalShape_valid rfl

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
