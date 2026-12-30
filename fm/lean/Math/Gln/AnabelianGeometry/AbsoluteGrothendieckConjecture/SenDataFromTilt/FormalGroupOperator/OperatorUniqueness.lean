import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.GaussNormMonotone
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem act_mem_tateAlgebraEqualRadius (hp3 : 3 ≤ p) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : Fin R → (rankOneBaseCp p).PS)
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) (i : Fin R) :
    senSemilinearAction p hp3 U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := by
  unfold senSemilinearAction
  simp only [Matrix.mulVec, dotProduct]
  refine Subring.sum_mem _ fun j _ => Subring.mul_mem _ ?_ ?_
  · exact (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.map_padicIntSeries_mem_and_gaussNorm_le_one (U σ i j) r hr0.le hr1).1
  · exact (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le (multFormalGroupFunctions p hp3) σ hr0 hr1 (hv j)).1

theorem diff_mono_radius (hp3 : 3 ≤ p) {R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)} {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r')
    (hr1 : r' < 1) {v w : Fin R → (rankOneBaseCp p).PS} (h : hasSenDerivative₂ p hp3 r' H U v w) :
    hasSenDerivative₂ p hp3 r H U v w := by
  obtain ⟨hv, hw, Hv, hHo, hHle, hfix, hT⟩ := h
  have mono := fun f hf => gaussNormMono_holds p r r' f hr hrr hf
  refine ⟨fun i => (mono _ (hv i)).1, fun i => (mono _ (hw i)).1, Hv, hHo, hHle, hfix, ?_⟩
  refine squeeze_zero (fun σ => AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r _) (fun σ => ?_) hT
  refine AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_le_of_forall_le r _ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg _ _) _ fun i => ?_
  have hx : MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (senSemilinearAction p hp3 U σ v i - v i) - w i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r' :=
    Subring.sub_mem _ (Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
      (Subring.sub_mem _ (act_mem_tateAlgebraEqualRadius hp3 U σ (hr.trans_le hrr) hr1 v hv i) (hv i))) (hw i)
  have hle := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm (p := p) (R := R) r' (fun k =>
    MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (senSemilinearAction p hp3 U σ v k - v k) - w k) i
  exact (mono _ hx).2.trans hle

theorem eq_zero_of_polyradiusGaussNorm_nonpos {r : ℝ} (hr : 0 < r) {f : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r)
    (h0 : polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) f ≤ 0) : f = 0 := by
  ext t
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hf t
  have hpos : 0 < t.prod (fun _ k => r ^ k) := by
    simp only [Finsupp.prod]
    exact Finset.prod_pos fun _ _ => pow_pos hr _
  have : ‖MvPowerSeries.coeff t f‖ ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hc hpos
    linarith
  rw [map_zero]
  exact norm_le_zero_iff.mp this

theorem pinnedOperatorUnique_holds : pinnedOperatorUnique := by
  intro p _ hp3 R H0 H U T T' r r' hG hH hHle hr hr' hrr hT hT' hP hP'
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Cp := ℂ_[p]) hr
  obtain ⟨hr0', hr1'⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Cp := ℂ_[p]) hr'
  have mono := fun f hf => gaussNormMono_holds p r r' f hr0 hrr hf
  set D := T - T' with hD
  have hkill : ∀ u w, hasSenDerivative₂ p hp3 r' H U u w → D.mulVec u = 0 := by
    intro u w hd
    have e1 := hP.1 u w (diff_mono_radius hp3 hr0 hrr hr1' hd)
    have e2 := hP'.1 u w hd
    funext i
    have := add_left_cancel (congrFun (e1.symm.trans e2) i)
    rw [hD, Matrix.sub_mulVec, Pi.sub_apply, this, sub_self]
    rfl
  have hDmem : ∀ i j, D i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun i j =>
    Subring.sub_mem _ (hT i j) (mono _ (hT' i j)).1
  set B : ℝ := ∑ i, ∑ j, polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (D i j) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _
  have hBle : ∀ i j, polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (D i j) ≤ B := by
    intro i j
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j,
      polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (D i j))
      (fun i _ => Finset.sum_nonneg fun j _ => AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (D i j))
      (fun j _ => AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) (Finset.mem_univ j)
  have key : ∀ i j, ∀ ε : ℝ, 0 < ε → polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (D i j) ≤ B * ε := by
    intro i j ε hε
    set e : Fin R → (rankOneBaseCp p).PS := Pi.single j 1 with he
    have hemem : ∀ k, e k ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r' := by
      intro k
      rw [he, Pi.single_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    obtain ⟨k, a, u, hu, hlt⟩ := hP'.2 e hemem ε hε
    set z : Fin R → (rankOneBaseCp p).PS := fun i => e i - ∑ l, MvPowerSeries.C (a l) * u l i with hz
    have hsum : D.mulVec (fun i => ∑ l, MvPowerSeries.C (a l) * u l i) = 0 := by
      have e1 : (fun i => ∑ l, MvPowerSeries.C (a l) * u l i) =
          ∑ l, (MvPowerSeries.C (a l) : (rankOneBaseCp p).PS) • u l := by
        funext i
        simp [Finset.sum_apply, smul_eq_mul]
      rw [e1, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      obtain ⟨w, hw⟩ := hu l
      rw [Matrix.mulVec_smul, hkill _ _ hw, smul_zero]
    have hcol : D i j = D.mulVec z i := by
      have h1 : D.mulVec e i = D i j := by
        simp [he, Matrix.mulVec, dotProduct, Pi.single_apply]
      have h2 : e = z + fun i => ∑ l, MvPowerSeries.C (a l) * u l i := by
        funext k; simp [hz]
      rw [← h1, h2, Matrix.mulVec_add, hsum, add_zero]
    have humem : ∀ l k, u l k ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r' := by
      intro l k
      obtain ⟨w, hw⟩ := hu l
      exact hw.1 k
    have hzmem : ∀ k, z k ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r' := by
      intro k
      refine Subring.sub_mem _ (hemem k) (Subring.sum_mem _ fun l _ => Subring.mul_mem _
        (MvPowerSeries.isRestricted_C _ _) (humem l k))
    have hzr : ∀ k, z k ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun k => (mono _ (hzmem k)).1
    have hbd := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_mulVec_le₂ r hr0.le D B hB0 hDmem hBle z hzr
    have hvz : vectorGaussNorm r z ≤ vectorGaussNorm r' z :=
      AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_le_of_forall_le r _ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg _ _) _ fun k =>
        (mono _ (hzmem k)).2.trans (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm (p := p) r' _ k)
    rw [hcol]
    calc _ ≤ vectorGaussNorm r (D.mulVec z) := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm (p := p) r _ i
      _ ≤ B * vectorGaussNorm r z := hbd.2
      _ ≤ B * ε := mul_le_mul_of_nonneg_left (hvz.trans hlt.le) hB0
  funext i j
  have h0 : polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (D i j) ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hB1 : 0 < B + 1 := by linarith
    have := key i j (δ / (B + 1)) (div_pos hδ hB1)
    have h2 : B * (δ / (B + 1)) ≤ δ := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ hB1]
      nlinarith
    linarith
  have := eq_zero_of_polyradiusGaussNorm_nonpos hr0 (hDmem i j) h0
  rw [hD, Matrix.sub_apply] at this
  exact sub_eq_zero.mp this

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
