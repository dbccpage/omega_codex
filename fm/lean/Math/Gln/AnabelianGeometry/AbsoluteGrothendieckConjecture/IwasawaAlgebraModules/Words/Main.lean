import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Words.LengthTwo
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Words.LinearEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.TruncatedMagnusSeries.Top
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cuspWordEigenDecomposition_holds : CuspWordEigenDecomposition p := by
  intro H V _ _ _ _ _ _ ρ g n α β x hM hW c hc R b μ hB hμ f c' v hf hat j hj Θ hΘ
  have hGB := eigenvectorLinearPartsSpan_holds p H V ρ g n α β x hM hW c hc R b μ hB hμ
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θ0, h0⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H V ρ R b μ hB hμ 2 _ _ h1 h1
  obtain ⟨Θ2, h2⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H V ρ R b μ hB hμ 2 _ _ hf h1
  obtain ⟨u0, hu0, hu, -⟩ := hGB.2 f c' v hf hat Θ2 h2
  have hWt := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.homSpannedByWeightsZeroOne_of_W01 p H V ρ hM.1.2.2.2.2.2 hW
  have hb := cuspSections_basicProperties_holds p H V ρ R b μ hμ
  have hone : infiniteMatrixMulVec p Θ0 truncOne = 0 := by
    have := hb.2.2.1 2 _ _ _ h0 1 (top_near_all p hB.2.1 fun σ => by simp)
    rwa [magnusTruncation_one p hμ] at this
  obtain ⟨k, t, u, w, hw, hs⟩ := exists_eigen_decomposition_words_length_two p Θ2 Θ0
    (fun x y => derivativeLeibnizRule_holds p H V ρ R b μ hμ 2 _ _ _ Θ2 Θ0 Θ2 h2 h0 h2 x y)
    (hb.2.1 2 _ _ _ h0) hone
    (fun m k hm0 hm hl => eigenvalue_zero_or_one_of_linear_part_ne_zero p hB hμ hWt h0 m k hm0 hm hl)
    (hGB.1 Θ0 h0) u0 hu0 hu
  refine ⟨k, t, fun l => wordExtendByZero p j (u l), w, fun l => ⟨(hw l).1, fun s hs2 => ?_⟩,
    fun s hs1 => ?_⟩
  · have htr := AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_trunc p (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span p) ρ b μ hμ hj f (fun _ => 1)
      Θ2 Θ h2 hΘ (wordExtendByZero p j (u l))
    rw [wordExtendByZero_tr p hj, (hw l).2] at htr
    have h3 := congrFun htr ⟨s.1, hs2⟩
    simp only [Pi.smul_apply, smul_eq_mul] at h3
    beta_reduce
    rw [wordExtendByZero_of p (u l) s hs2]
    exact h3.symm
  · have hs2 : s.1.length ≤ 2 := hs1.trans (by norm_num)
    simp only [wordExtendByZero_of p _ s hs2]
    exact hs ⟨s.1, hs2⟩ hs1

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
