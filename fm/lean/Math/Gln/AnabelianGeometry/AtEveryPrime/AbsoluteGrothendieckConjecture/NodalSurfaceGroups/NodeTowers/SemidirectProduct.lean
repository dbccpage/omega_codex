import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.SemidirectProduct
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Notation

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime ArithAtEveryPrime)
open AbsoluteGrothendieck.SmoothCurveNoNode (Sct)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_hyp_atEveryPrime {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X) :
    ∃ (_ : IsTopologicalGroup (galoisSemidirect A.ρ1)) (_ : CompactSpace (galoisSemidirect A.ρ1)) (_ : T2Space (galoisSemidirect A.ρ1))
      (_ : TotallyDisconnectedSpace (galoisSemidirect A.ρ1)) (a b : Fin X.g → (⊤ : Subgroup (galoisSemidirectRight A.ρ1).ker)),
      Sct (galoisSemidirectRight A.ρ1) (semidirectKernelEquiv A.ρ1) A.ρ1 ∧ IsCyclotomicSurfaceExtension p (galoisSemidirectRight A.ρ1) a b := by
  have i1 := isTopologicalGroup_galoisSemidirect A.ρ1 A.cont
  have : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  have i2 : CompactSpace (galoisSemidirect A.ρ1) := (semidirectHomeomorph A.ρ1).symm.compactSpace
  have i3 : T2Space (galoisSemidirect A.ρ1) := (semidirectHomeomorph A.ρ1).symm.t2Space
  have i4 : TotallyDisconnectedSpace (galoisSemidirect A.ρ1) := (semidirectHomeomorph A.ρ1).symm.totallyDisconnectedSpace
  have hs : Sct (galoisSemidirectRight A.ρ1) (semidirectKernelEquiv A.ρ1) A.ρ1 := by
    refine ⟨A.G1_open, continuous_semidirectKernelEquiv A.ρ1, (SemidirectProduct.inr : A.G1 →* X.F ⋊[A.ρ1] A.G1), ?_, fun σ => rfl,
      fun σ v => ?_⟩
    · exact continuous_induced_rng.2 (continuous_const.prodMk continuous_id)
    · refine Eq.trans ?_ (tw_conj A.ρ1 (semidirectMk A.ρ1 1 σ) v).symm
      rw [semidirectAction_apply₃]
      show _ = ((tw_j A.ρ1 (1 * A.ρ1 σ v * 1⁻¹) : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1)
      rw [one_mul, inv_one, mul_one]
      rfl
  refine ⟨i1, i2, i3, i4, _, _, hs, A.G1_open, sr_cont A.ρ1, fun σ => ⟨semidirectMk A.ρ1 1 σ, rfl⟩,
    proP_of_continuous_mulEquiv (semidirectKernelEquiv A.ρ1) (continuous_semidirectKernelEquiv A.ρ1) X.hyp.1.2.2.1,
    tw_surf (semidirectKernelEquiv A.ρ1) (continuous_semidirectKernelEquiv A.ρ1) (continuous_semidirectKernelEquiv_symm A.ρ1) X.hyp.2.1, fun e l l' hl hl' => ?_,
    SmoothCurveNoNode.TowerAssembly₂.extensionHypothesisOfSection_holds A.G1 A.G1 X.H0 (galoisSemidirect A.ρ1) X.F (galoisSemidirectRight A.ρ1) (semidirectKernelEquiv A.ρ1) A.ρ1 X.ρ (sr_cont A.ρ1) hs
      ⟨A.G1_open, A.cont, A.mem, A.res⟩ A.ht X.w01⟩
  have k0 : ∀ l : (galoisSemidirectRight A.ρ1).ker → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ fun z : X.F => l (semidirectKernelEquiv A.ρ1 z) :=
    fun l hl => tw_hom (semidirectKernelEquiv A.ρ1).toMonoidHom (continuous_semidirectKernelEquiv A.ρ1) hl
  have k : ∀ l : (galoisSemidirectRight A.ρ1).ker → ℤ_[p], IsHom p ⊤ l → ∀ z : X.F,
      l (MulAut.conjNormal e (semidirectKernelEquiv A.ρ1 z)) = l (semidirectKernelEquiv A.ρ1 (A.ρ1 (galoisSemidirectRight A.ρ1 e) z)) := fun l hl z => by
    rw [semidirect_conjNormal_kerEmbedding]
    exact MalnormalProcyclic.isHom_map_conj p (k0 l hl) (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h := A.marked (galoisSemidirectRight A.ρ1 e) _ _ (k0 l hl) (k0 l' hl')
  simp only [SecondMomentModules.om, k l hl, k l' hl'] at h ⊢
  exact h

end

end AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
