import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

theorem concl_zero (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin 0) (Fin 0) (padicIntSeries p)) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) :
    senOperatorConclusion p hp3 0 H0 U := by
  refine ⟨H0, 0, (multFormalGroupData p hp3).n0, 0, hH0, le_rfl, fun _ _ i => i.elim0, fun _ _ =>
    Subsingleton.elim _ _, le_rfl, fun _ _ i => i.elim0, fun n => ⟨?_, ?_⟩⟩
  · intro v w _
    funext i
    exact i.elim0
  · intro v _ ε hε
    refine ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
    simp only [vectorGaussNorm, Real.iSup_of_isEmpty]
    exact hε

theorem senOperatorOfTiltDerivative_holds : senOperatorOfTiltDerivative := by
  intro hP p _ hp3 Cb _ _ _ _ _ _ TD hCl R H0 U hG
  obtain ⟨hRho, hCoc, hOp, hUniq, hComm, hMono, hJt⟩ := hP
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.1
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    exact concl_zero p hp3 H0 U hH0
  obtain ⟨hv0, hv1, hcn, hrn, hmem, hmono, hcof⟩ := hRho p hp3 Cb TD
  haveI : Nonempty (Fin R × ℕ) := ⟨(⟨0, hR⟩, 0)⟩
  set vb : Cb := TD.eps 0 - 1 with hvb
  obtain ⟨hcU, hcN, hpr⟩ := hCoc p hp3 Cb TD R H0 U vb hR hG hv0 hv1
  obtain ⟨c, hc⟩ := hCl (Fin R × ℕ) H0 (tiltCocycle p U vb) (fun n => untiltCocycle p TD U vb n) hH0 hcU
    hcN hpr
  choose Th hTh using hc
  have hO := fun n => hOp p hp3 Cb TD R H0 H0 U vb n (Th n) hR hG hH0 le_rfl hv0 hv1 (hTh n).1
    (hTh n).2.2
  set Tn : ℕ → Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS :=
    fun n => columnSeriesMatrix p (sharpRadiusElement p TD vb n) (Th n) with hTn
  have htate : ∀ n i j, Tn n i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (torsionPointRadius p n) := by
    intro n i j
    have := (hO n).1 i j
    rw [hcn n] at this
    exact this
  have hgauss : ∀ n i j, polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => torsionPointRadius p n) (Tn n i j) ≤
      (p : ℝ) ^ ((n : ℝ) + c) := by
    intro n i j
    have := (hO n).2.1 i j
    rw [hcn n] at this
    exact this.trans (hTh n).2.1
  have hpin : ∀ n, isSenOperatorAtRadius₂ p hp3 (torsionPointRadius p n) H0 U (Tn n) := by
    intro n
    have := (hO n).2.2.2
    rw [hcn n] at this
    exact this
  have heq : ∀ n, Tn n = Tn 0 := fun n =>
    (hUniq p hp3 R H0 H0 U (Tn 0) (Tn n) (torsionPointRadius p 0) (torsionPointRadius p n) hG hH0 le_rfl (hmem 0)
      (hmem n) (hmono 0 n (Nat.zero_le n)) (htate 0) (htate n) (hpin 0) (hpin n)).symm
  have hpos : ∀ r ∈ admissibleNormRadii ℂ_[p] p, 0 < r := by
    intro r hr
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _) hr.1
  have hrpos : ∀ n, 0 < AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n := by
    intro n
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact Real.rpow_pos_of_pos hp0 _
  refine ⟨H0, Tn 0, (multFormalGroupData p hp3).n0, c, hH0, le_rfl, ?_, ?_, le_rfl, ?_, ?_⟩
  · intro r hr i j
    obtain ⟨n, hn⟩ := hcof r hr
    have := hMono p r (torsionPointRadius p n) (Tn n i j) (hpos r hr) hn (htate n i j)
    rw [heq n] at this
    exact this.1
  · exact hComm p hp3 R H0 H0 U (Tn 0) (torsionPointRadius p 0) hG hH0 le_rfl (hmem 0) (htate 0) (hpin 0)
  · intro n hn i j
    have hm := hMono p (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) (torsionPointRadius p n) (Tn n i j) (hrpos n) (hrn n)
      (htate n i j)
    rw [heq n] at hm
    have hj := hJt p hp3 n hn (Tn 0 i j) hm.1
    have hg := hgauss n i j
    rw [heq n] at hg
    exact hj.trans (hm.2.trans hg)
  · intro n
    rw [← heq n]
    exact hpin n

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
