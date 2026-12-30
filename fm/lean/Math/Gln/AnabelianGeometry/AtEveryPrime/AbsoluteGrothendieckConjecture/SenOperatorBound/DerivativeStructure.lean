import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DerivativeStructure
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Words.LinearEigenvalues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs


namespace AbsoluteGrothendieck.SenOperatorTraceBound.St
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound

noncomputable section
open AbsoluteGrothendieck.TruncatedMagnusSeries.Top AbsoluteGrothendieck.IwasawaAlgebraModules.CuspWordEigenvectors
variable (p : ℕ) [Fact p.Prime]

theorem st_str_atEveryPrime : DerivationWithEigenvectorsAtEveryPrime p := by
  intro H V _ _ _ _ _ _ ρ g n α β x hM hW c hc R b μ hB hμ Θ hΘ
  have hGB := eigenvectorLinearPartsSpan_holds_atEveryPrime p H V ρ g n α β x hM hW c hc R b μ hB hμ
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θ0, h0⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex_atEveryPrime p H V ρ R b μ hB hμ 2 _ _ h1 h1
  have hWt := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.homSpannedByWeightsZeroOne_of_W01 p H V ρ hM.1.2.2.2.2.2 hW
  have hb := cuspSections_basicProperties_holds p H V ρ R b μ hμ
  have hone : infiniteMatrixMulVec p Θ0 truncOne = 0 := by
    have := hb.2.2.1 2 _ _ _ h0 1 (top_near_all p hB.2.1 fun σ => by simp)
    rwa [magnusTruncation_one p hμ] at this
  have hnil := hb.2.1 2 _ _ _ h0
  refine ⟨⟨fun x y => ?_, fun y => ?_⟩, ?_⟩
  · simp only [st_tt]
    exact derivativeLeibnizRule_holds p H V ρ R b μ hμ 4 _ _ _ Θ Θ Θ hΘ hΘ hΘ x y
  · rw [st_tt]; exact hb.2.1 4 _ _ _ hΘ y
  have key : ∀ (m : W0 R 2 → ℂ_[p]) (e : ℂ_[p]), (e = 0 ∨ e = 1) → m emptyWord = 0 →
      infiniteMatrixMulVec p Θ0 m = e • m → seriesLinearPart m ∈
        {a : Fin R → ℂ_[p] | ∃ z e, IsLowWeightEigenvectorModLength3 p Θ z e ∧ a = fun i => z (s1 i)} := by
    intro m e he hm0 hm
    have htr := AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_trunc p (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span p) ρ b μ hμ (show 2 ≤ 4 by norm_num)
      _ _ Θ0 Θ h0 hΘ (wordExtendByZero p 4 m)
    rw [wordExtendByZero_tr p (show 2 ≤ 4 by norm_num), hm] at htr
    refine ⟨wordExtendByZero p 4 m, e, ⟨he, fun w hw => ?_, fun w hw => ?_⟩, ?_⟩
    · have hw2 : w.1.length ≤ 2 := by omega
      rw [wordExtendByZero_of p m w hw2]
      have : (⟨w.1, hw2⟩ : W0 R 2) = emptyWord := Subtype.ext (List.length_eq_zero_iff.1 (show w.1.length = 0 by omega))
      rw [this, hm0]
    · have hw2 : w.1.length ≤ 2 := by omega
      have h3 := congrFun htr ⟨w.1, hw2⟩
      simp only [Pi.smul_apply, smul_eq_mul] at h3
      rw [st_tt, Pi.sub_apply, Pi.smul_apply, wordExtendByZero_of p m w hw2, smul_eq_mul, h3, sub_self]
    · funext i
      rw [wordExtendByZero_of p m _ (by simp)]
      rfl
  rw [eq_top_iff, ← hGB.1 Θ0 h0]
  unfold KK
  refine Submodule.span_mono ?_
  rintro y ⟨m, k, hm, rfl⟩
  by_cases hk : k = 0
  · have := key (m - m emptyWord • truncOne) 0 (Or.inl rfl) (by simp [truncOne])
      (by rw [app_sub, app_smul, hone, hm, hk]; simp)
    convert this using 1
    funext i; simp [seriesLinearPart, truncOne]
  · have hz : m emptyWord = 0 := by
      have h1 := congrFun hm emptyWord
      rw [hnil m, Pi.smul_apply, smul_eq_mul] at h1
      rcases mul_eq_zero.1 h1.symm with h2 | h2
      · exact absurd (by exact_mod_cast h2) hk
      · exact h2
    by_cases hl : seriesLinearPart m = 0
    · have := key 0 0 (Or.inl rfl) rfl (by simp [app_zero])
      rw [hl]; exact this
    · rcases eigenvalue_zero_or_one_of_linear_part_ne_zero_atEveryPrime p hB hμ hWt h0 m k hz hm hl with h1 | h1
      · exact absurd h1 hk
      · exact key m 1 (Or.inr rfl) hz (by rw [hm, h1]; simp)

end

end AbsoluteGrothendieck.SenOperatorTraceBound.St
