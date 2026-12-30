import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.Derivation

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem l_restr (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (j : Fin S.g) :
    IsRestricted (fun _ : Fin S.g => r) (D.l j) := by
  classical
  obtain ⟨B, hB⟩ := D.shape_bound
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have habs : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
  have h3 : Tendsto (fun n : ℕ => ((p ^ n : ℕ) : ℝ) ^ 1 * r ^ (p ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 habs).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp1)
  unfold IsRestricted
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB1 : 0 < |B| + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h3.eventually (gt_mem_nhds (div_pos hε hB1)))
  rw [eventually_cofinite]
  refine ((Finset.univ ×ˢ Finset.range N).image
    (fun q : Fin S.g × ℕ => Finsupp.single q.1 (p ^ q.2))).finite_toSet.subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at ht
  have hne : coeff t (D.l j) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul, abs_zero] at ht
    linarith
  have hex : ∃ (i : Fin S.g) (n : ℕ), t = Finsupp.single i (p ^ n) := by
    by_contra hc
    push Not at hc
    exact hne (D.shape_zero j t hc)
  obtain ⟨i, n, rfl⟩ := hex
  simp only [Finset.coe_image, Finset.coe_product, Finset.coe_univ, Finset.coe_range,
    Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_Iio, true_and, Prod.exists]
  refine ⟨i, n, ?_, rfl⟩
  by_contra hn
  push Not at hn
  have h4 := hN n hn
  have hprod : (Finsupp.single i (p ^ n)).prod (fun _ e => r ^ e) = r ^ (p ^ n) :=
    Finsupp.prod_single_index (pow_zero r)
  rw [hprod] at ht
  have hrp : 0 < r ^ (p ^ n) := pow_pos hr0 _
  have h5 : ‖coeff (Finsupp.single i (p ^ n)) (D.l j)‖ * r ^ (p ^ n) ≤
      (|B| + 1) * ((p : ℝ) ^ n * r ^ (p ^ n)) := by
    calc ‖coeff (Finsupp.single i (p ^ n)) (D.l j)‖ * r ^ (p ^ n)
        ≤ (B * (p : ℝ) ^ n) * r ^ (p ^ n) := mul_le_mul_of_nonneg_right (hB i j n) hrp.le
      _ ≤ ((|B| + 1) * (p : ℝ) ^ n) * r ^ (p ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ hrp.le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [le_abs_self B]
      _ = (|B| + 1) * ((p : ℝ) ^ n * r ^ (p ^ n)) := by ring
  have h6 : (p : ℝ) ^ n * r ^ (p ^ n) < ε / (|B| + 1) := by
    have := h4
    rw [Nat.cast_pow, pow_one] at this
    exact this
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) hrp.le)] at ht
  have h7 : (|B| + 1) * ((p : ℝ) ^ n * r ^ (p ^ n)) < ε := by
    rw [lt_div_iff₀ hB1] at h6; linarith
  linarith

theorem l_tate (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (j : Fin S.g) :
    D.l j ∈ tateAlgebraEqualRadius Cp S.g r :=
  l_restr D r hr0 hr1 j

theorem formalLogarithmData_derivation_property : D.Pds := by
  refine ⟨curveDerivation_subst_curveLog D, curveDerivation_unitSeries D, curveDerivation_subst_pSeries D, ?_, ?_, fun r hr0 hr1 j => l_tate D r hr0 hr1 j⟩
  · rw [curveDerivation_curveLog, if_pos rfl]
  · intro m
    rw [curveDerivation_curveLog, if_neg (Fin.succ_ne_zero m)]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
