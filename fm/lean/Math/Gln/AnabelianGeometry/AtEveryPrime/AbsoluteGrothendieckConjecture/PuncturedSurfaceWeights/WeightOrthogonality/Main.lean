import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOrthogonality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weights_orthogonal_in_double_atEveryPrime : WeightsOrthogonalInDoubleOfSumNeOneAtEveryPrime p := by
  intro hGRP hPHI H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD hn1
    c c' w w' hw hw' hww W hWn hWo g' a' b' hS y y' hy hy' l hl hdual
  have hPF : ProP p F := hM.1.2.2.1
  obtain ⟨-, -, hdesc⟩ := hGRP F g n α β x hPF hM.2.1 D G A B i i' r t c0 hD
  obtain ⟨s, y0, rfl, hy0⟩ := hdesc W c y hWn hWo hy
  obtain ⟨s', y0', rfl, hy0'⟩ := hdesc W c' y' hWn hWo hy'
  have hic : Continuous i := hD.2.2.1
  have hWn' : (W.comap i).Normal := hWn.comap i
  have hWo' : IsOpen ((W.comap i : Subgroup F) : Set F) := hWo.preimage hic
  obtain ⟨H1, a, hH1o, hH1H0, -, ha, h1⟩ := hw (W.comap i) hWn' hWo' y0 hy0
  obtain ⟨H2, a2, hH2o, hH2H0, -, ha2, h2⟩ := hw' (W.comap i) hWn' hWo' y0' hy0'
  obtain ⟨H3, hH3o, hH3H0, h3⟩ :=
    hPHI H0 F ρ g n α β x hM D G A B i i' r t c0 hD hn1 W hWn hWo g' a' b' hS
  have hmem0 : y0 ∈ W.comap i := mem_of_isLift hy0
  have hmem0' : y0' ∈ W.comap i := mem_of_isLift hy0'
  have hyW' : s' * i y0' * s'⁻¹ ∈ W := hWn.conj_mem _ hmem0' s'
  by_contra hne
  refine tate_false_of_mul_eq_chiZ_of_weights_sum_ne_one p (H0 := H0) (diffQuotientLimitZero_holds_atEveryPrime hM.1.1) (H := H1 ⊓ H2 ⊓ H3) ?_ ?_ ha ha2 hww ?_
  · simp only [Subgroup.coe_inf]; exact (hH1o.inter hH2o).inter hH3o
  · exact fun z hz => hH1H0 hz.1.1
  intro σ hσ
  obtain ⟨u, hua, hu⟩ := h1 σ hσ.1.1
  obtain ⟨u', hua', hu'⟩ := h2 σ hσ.1.2
  obtain ⟨φ, hφc, hφi, hφW, hφom⟩ := h3 σ hσ.2
  refine ⟨u, u', hua, hua', ?_⟩
  have hφWm : ∀ z ∈ W, φ z ∈ W := fun z hz => by
    have := W.mul_mem hz (hφW z); simpa using this
  have hφh : ∀ l, IsHom p W l → IsHom p W (fun z => l (φ z)) := fun l hl =>
    ⟨hl.1.comp hφc.continuousOn hφWm, fun z hz z' hz' => by
      simp only [map_mul]; exact hl.2 _ (hφWm z hz) _ (hφWm z' hz')⟩
  have hφj : ∀ z, φ (i z) = 1 * i (ρ σ z) * 1⁻¹ := fun z => by simp [hφi]
  have key := mul_sub_cyclotomic_mul_dual_eq_zero p hS φ hφWm hφh (Units.ne_zero _) hφom hyW'
    (multiplier_conj_image_in_double p ρ i hic hWn φ hφW W.one_mem σ hφj hmem0 s hu)
    (multiplier_conj_image_in_double p ρ i hic hWn φ hφW W.one_mem σ hφj hmem0' s' hu') hl hdual
  rcases mul_eq_zero.1 key with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hne

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble
