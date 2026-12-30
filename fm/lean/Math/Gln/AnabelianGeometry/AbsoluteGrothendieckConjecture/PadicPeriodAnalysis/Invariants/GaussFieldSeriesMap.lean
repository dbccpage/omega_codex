import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.GaussFieldPolynomialMap
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem coe_mvPolynomial_sub (P Q : MvPolynomial (Fin S.g) Cp) :
    ((P - Q : MvPolynomial (Fin S.g) Cp) : S.PS) = (P : S.PS) - (Q : S.PS) := by
  ext I; simp [MvPolynomial.coeff_coe]

theorem tendsto_polyradiusGaussNorm_sub_boxTruncation {f : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) :
    Tendsto (fun N => polyradiusGaussNorm S.rad (f - (seriesBoxTruncation S N f : S.PS))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hE : {I | ¬ ‖MvPowerSeries.coeff I f‖ * I.prod (S.rad · ^ ·) < ε / 2}.Finite :=
    Filter.eventually_cofinite.mp (hf.eventually (gt_mem_nhds hε2))
  refine ⟨hE.toFinset.sup fun I => Finset.univ.sup fun i => I i, fun N hN => ?_⟩
  have hle : polyradiusGaussNorm S.rad (f - (seriesBoxTruncation S N f : S.PS)) ≤ ε / 2 := by
    refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le hε2.le fun I => ?_
    rw [coeff_sub_T]
    split_ifs with hI
    · rw [norm_zero, zero_mul]; exact hε2.le
    · by_contra hc
      apply hI
      rw [le_boxExponent_iff]
      intro i
      have hmem : I ∈ hE.toFinset := by
        rw [Set.Finite.mem_toFinset]; exact fun h => hc h.le
      calc I i ≤ Finset.univ.sup fun i => I i := Finset.le_sup (f := fun i => I i) (Finset.mem_univ i)
        _ ≤ hE.toFinset.sup fun I => Finset.univ.sup fun i => I i :=
            Finset.le_sup (f := fun I => Finset.univ.sup fun i => I i) hmem
        _ ≤ N := hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _)]
  linarith

theorem sub_T_mem {f : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) (N : ℕ) :
    f - (seriesBoxTruncation S N f : S.PS) ∈ polyradiusTateAlgebra Cp S.g S.rad :=
  sub_mem hf (seriesBoxTruncation_mem S N f)

theorem cauchySeq_polynomialMap_boxTruncation {f : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) :
    CauchySeq fun N => polyToGaussField S (seriesBoxTruncation S N f) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (tendsto_polyradiusGaussNorm_sub_boxTruncation S hf) ε hε
  refine ⟨N0, fun n hn => ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_polynomialMap_eq_polyradiusGaussNorm, coe_mvPolynomial_sub S]
  have e : ((seriesBoxTruncation S n f : S.PS) - (seriesBoxTruncation S N0 f : S.PS)) =
      (f - (seriesBoxTruncation S N0 f : S.PS)) + -(f - (seriesBoxTruncation S n f : S.PS)) := by ring
  rw [e]
  have h1 := hN0 n hn
  have h2 := hN0 N0 le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _)] at h1 h2
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max (fun i => rad_pos₂ S i) (sub_T_mem S hf N0)
    (neg_mem (sub_T_mem S hf n))).trans_lt (max_lt h2 ?_)
  rw [show polyradiusGaussNorm S.rad (-(f - (seriesBoxTruncation S n f : S.PS))) = polyradiusGaussNorm S.rad (f - (seriesBoxTruncation S n f : S.PS))
    from MvPowerSeries.gaussNorm_neg _ _ (fun a => norm_neg a) _]
  exact h1

def seriesToGaussField (f : S.PS) : polydiscGaussField S := limUnder atTop fun N => polyToGaussField S (seriesBoxTruncation S N f)

theorem seriesToGaussField_tendsto {f : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) :
    Tendsto (fun N => polyToGaussField S (seriesBoxTruncation S N f)) atTop (𝓝 (seriesToGaussField S f)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_polynomialMap_boxTruncation S hf))

theorem gauss_T_tendsto {f : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) :
    Tendsto (fun N => polyradiusGaussNorm S.rad (seriesBoxTruncation S N f : S.PS)) atTop (𝓝 (polyradiusGaussNorm S.rad f)) := by
  have hlow : Tendsto (fun N => polyradiusGaussNorm S.rad f - polyradiusGaussNorm S.rad (f - (seriesBoxTruncation S N f : S.PS)))
      atTop (𝓝 (polyradiusGaussNorm S.rad f)) := by
    simpa using tendsto_const_nhds.sub (tendsto_polyradiusGaussNorm_sub_boxTruncation S hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun N => ?_)
    (fun N => gauss_T_le S hf N)
  have e : f = (seriesBoxTruncation S N f : S.PS) + (f - (seriesBoxTruncation S N f : S.PS)) := by ring
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max (fun i => rad_pos₂ S i) (seriesBoxTruncation_mem S N f)
    (sub_T_mem S hf N)
  rw [← e] at h
  have := max_le_add_of_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg S.rad (seriesBoxTruncation S N f : S.PS))
    (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg S.rad (f - (seriesBoxTruncation S N f : S.PS)))
  linarith

theorem norm_seriesMap_eq_polyradiusGaussNorm {f : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) :
    ‖seriesToGaussField S f‖ = polyradiusGaussNorm S.rad f := by
  have h1 := (seriesToGaussField_tendsto S hf).norm
  have h2 : (fun N => ‖polyToGaussField S (seriesBoxTruncation S N f)‖) = fun N => polyradiusGaussNorm S.rad (seriesBoxTruncation S N f : S.PS) :=
    funext fun N => norm_polynomialMap_eq_polyradiusGaussNorm S _
  rw [h2] at h1
  exact tendsto_nhds_unique h1 (gauss_T_tendsto S hf)

theorem seriesToGaussField_add {f g : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) (hg : g ∈ polyradiusTateAlgebra Cp S.g S.rad) :
    seriesToGaussField S (f + g) = seriesToGaussField S f + seriesToGaussField S g := by
  have h := (seriesToGaussField_tendsto S hf).add (seriesToGaussField_tendsto S hg)
  have e : (fun N => polyToGaussField S (seriesBoxTruncation S N f) + polyToGaussField S (seriesBoxTruncation S N g)) =
      fun N => polyToGaussField S (seriesBoxTruncation S N (f + g)) := by
    funext N; simp only [seriesBoxTruncation, map_add]
  rw [e] at h
  exact tendsto_nhds_unique (seriesToGaussField_tendsto S (add_mem hf hg)) h

theorem seriesToGaussField_mul {f g : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) (hg : g ∈ polyradiusTateAlgebra Cp S.g S.rad) :
    seriesToGaussField S (f * g) = seriesToGaussField S f * seriesToGaussField S g := by
  have hrad : ∀ i, 0 < S.rad i := fun i => rad_pos₂ S i
  have h := (seriesToGaussField_tendsto S hf).mul (seriesToGaussField_tendsto S hg)
  have hd : Tendsto (fun N => polyToGaussField S (seriesBoxTruncation S N (f * g)) -
      polyToGaussField S (seriesBoxTruncation S N f) * polyToGaussField S (seriesBoxTruncation S N g)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ N, ‖polyToGaussField S (seriesBoxTruncation S N (f * g)) - polyToGaussField S (seriesBoxTruncation S N f) * polyToGaussField S (seriesBoxTruncation S N g)‖ ≤
        max (polyradiusGaussNorm S.rad (f * g - (seriesBoxTruncation S N (f * g) : S.PS)))
          (max (polyradiusGaussNorm S.rad (f - (seriesBoxTruncation S N f : S.PS)) * polyradiusGaussNorm S.rad g)
            (polyradiusGaussNorm S.rad f * polyradiusGaussNorm S.rad (g - (seriesBoxTruncation S N g : S.PS)))) := by
      intro N
      rw [← map_mul, ← map_sub, norm_polynomialMap_eq_polyradiusGaussNorm, coe_mvPolynomial_sub S, MvPolynomial.coe_mul]
      set a := f * g - (seriesBoxTruncation S N (f * g) : S.PS)
      set b := f - (seriesBoxTruncation S N f : S.PS)
      set c := g - (seriesBoxTruncation S N g : S.PS)
      have e : (seriesBoxTruncation S N (f * g) : S.PS) - (seriesBoxTruncation S N f : S.PS) * (seriesBoxTruncation S N g : S.PS) =
          -a + (b * g + (seriesBoxTruncation S N f : S.PS) * c) := by
        simp only [a, b, c]; ring
      have ha : a ∈ polyradiusTateAlgebra Cp S.g S.rad := sub_T_mem S (mul_mem hf hg) N
      have hb' : b ∈ polyradiusTateAlgebra Cp S.g S.rad := sub_T_mem S hf N
      have hc : c ∈ polyradiusTateAlgebra Cp S.g S.rad := sub_T_mem S hg N
      rw [e]
      refine (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max hrad (neg_mem ha)
        (add_mem (mul_mem hb' hg) (mul_mem (seriesBoxTruncation_mem S N f) hc))).trans (max_le_max ?_ ?_)
      · exact (show polyradiusGaussNorm S.rad (-a) = polyradiusGaussNorm S.rad a from
          MvPowerSeries.gaussNorm_neg _ _ (fun x => norm_neg x) _).le
      · refine (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max hrad (mul_mem hb' hg)
          (mul_mem (seriesBoxTruncation_mem S N f) hc)).trans (max_le_max ?_ ?_)
        · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul hrad hb' hg]
        · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul hrad (seriesBoxTruncation_mem S N f) hc]
          exact mul_le_mul_of_nonneg_right (gauss_T_le S hf N)
            (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _)
    refine squeeze_zero (fun N => norm_nonneg _) hb ?_
    have t1 := tendsto_polyradiusGaussNorm_sub_boxTruncation S (mul_mem hf hg)
    have t2 := (tendsto_polyradiusGaussNorm_sub_boxTruncation S hf).mul_const (polyradiusGaussNorm S.rad g)
    have t3 := (tendsto_polyradiusGaussNorm_sub_boxTruncation S hg).const_mul (polyradiusGaussNorm S.rad f)
    simpa using t1.max (t2.max t3)
  have h3 := (seriesToGaussField_tendsto S (mul_mem hf hg)).sub h
  have h4 : Tendsto (fun N => polyToGaussField S (seriesBoxTruncation S N (f * g)) -
      polyToGaussField S (seriesBoxTruncation S N f) * polyToGaussField S (seriesBoxTruncation S N g)) atTop
      (𝓝 (seriesToGaussField S (f * g) - seriesToGaussField S f * seriesToGaussField S g)) := h3
  exact sub_eq_zero.1 (tendsto_nhds_unique h4 hd)

theorem seriesToGaussField_poly (P : MvPolynomial (Fin S.g) Cp) : seriesToGaussField S (P : S.PS) = polyToGaussField S P := by
  have hev : ∀ᶠ N in atTop, polyToGaussField S (seriesBoxTruncation S N (P : S.PS)) = polyToGaussField S P := by
    refine Filter.eventually_atTop.2 ⟨P.support.sup fun I => Finset.univ.sup fun i => I i, fun N hN => ?_⟩
    congr 1
    ext I
    rw [seriesBoxTruncation, CompatibilityTheory.MvPowerSeries.coeff_trunc', CompatibilityTheory.MvPolynomial.coeff_coe]
    split_ifs with hI
    · rfl
    · symm
      by_contra hc
      apply hI
      rw [le_boxExponent_iff]
      intro i
      calc I i ≤ Finset.univ.sup fun i => I i := Finset.le_sup (f := fun i => I i) (Finset.mem_univ i)
        _ ≤ P.support.sup fun I => Finset.univ.sup fun i => I i :=
            Finset.le_sup (f := fun I => Finset.univ.sup fun i => I i) (CompatibilityTheory.MvPolynomial.mem_support_iff.2 hc)
        _ ≤ N := hN
  exact tendsto_nhds_unique (seriesToGaussField_tendsto S (isRestricted_rad_coe_mvPolynomial S P))
    (tendsto_const_nhds.congr' (hev.mono fun N h => h.symm))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
