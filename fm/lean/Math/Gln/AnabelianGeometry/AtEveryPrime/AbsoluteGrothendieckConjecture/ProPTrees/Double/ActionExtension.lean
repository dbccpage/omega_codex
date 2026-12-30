import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.ActionExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem actionExtendsToDouble_holds_atEveryPrime : ActionExtendsToDoubleNearOneAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD _ W hWn hWo
  choose e he hex hρ using hM.2.2
  have := Fr_normal p (D := D)
  let W' : Subgroup D := W ⊓ modPHomCommonKernel p D
  have hW'n : W'.Normal := Subgroup.normal_inf_normal _ _
  have hW'o : IsOpen (W' : Set D) := hWo.inter (Fr_open p hD.2.1)
  let N : Subgroup F := W'.comap i ⊓ W'.comap i'
  have hNn : N.Normal := by
    have : (W'.comap i).Normal := Subgroup.Normal.comap hW'n i
    have : (W'.comap i').Normal := Subgroup.Normal.comap hW'n i'
    exact Subgroup.normal_inf_normal _ _
  have hNo : IsOpen (N : Set F) := (hW'o.preimage hD.2.2.1).inter (hW'o.preimage hD.2.2.2.1)
  obtain ⟨H, hHo, hHH0, hH⟩ := vanishingOfLocalVanishing_holds₂_atEveryPrime p H0 F ρ g n α β x hM e he hex N hNn hNo
  refine ⟨H, hHo, hHH0, fun σ hσ => ?_⟩
  obtain ⟨hTN, hTc⟩ := hH σ hσ
  have hc : Continuous (ρ σ) := hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨φ, hφ, hφi, ⟨s, -, hφi'⟩, -, hφW⟩ := ActionOnDouble.phi_ext p hD e he hex W' hW'n hW'o
    (ρ σ).toMonoidHom hc (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) hTN hTc
  have hs := surjective_of_inv_mul_mem_modPHomCommonKernel p hD.1 φ hφ fun z => (hφW z).2
  exact ⟨MulEquiv.ofBijective φ ⟨surfaceGroup_hopfian p hD.1 hD.2.1 φ hφ hs, hs⟩, hφ, hφi, ⟨s, hφi'⟩,
    fun z => (hφW z).1⟩

end

end AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
