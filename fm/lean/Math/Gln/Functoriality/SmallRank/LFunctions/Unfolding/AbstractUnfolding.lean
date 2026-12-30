import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AbstractUnfolding
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Normed.Group.Tannery
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ N : Subgroup H} [Countable Γ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SigmaFinite μ] {D : Set H} {ν : Measure N} [ν.IsMulLeftInvariant] [SFinite ν]
  [ν.IsInvInvariant] {E : Set N} {ι : Type} {r : ι → H}
theorem meas_lint {m : H → ℝ≥0∞} (hm : Measurable m) : Measurable fun h => ∫⁻ x, m (x.1 * h) ∂ν := by
  have hc : Continuous fun p : H × N => p.2.1 * p.1 := by fun_prop
  exact (hm.comp hc.measurable).lintegral_prod_right'
theorem summable_of_enorm {κ : Type} {f : κ → ℂ} {g : κ → ℝ≥0∞} (h : ∀ i, ‖f i‖ₑ ≤ g i)
    (hg : ∑' i, g i ≠ ∞) : Summable f :=
  Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1
    (ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum h)))
theorem ae_summable (hD : IsFundamentalDomain Γ D μ) (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν)
    (hE1 : ν E = 1) (hr : RepsOf Γ N r) {m : H → ℂ} {χ : N → ℂ} (hm : Measurable m)
    (hi : Integrable m μ) (hχ1 : ∀ x, ‖χ x‖ = 1) :
    ∀ᵐ g ∂μ.restrict D, Summable fun i => ∫ x, m (x.1 * (r i * g)) * (χ x)⁻¹ ∂ν := by
  have := hr.countable
  have hf : ∫⁻ g in D, ∑' i, ∫⁻ x, ‖m (x.1 * (r i * g))‖ₑ ∂ν ∂μ ≠ ∞ := by
    rw [unfold_lint hD hE hE1 hr hm.enorm]; exact hi.2.ne
  filter_upwards [ae_lt_top (Measurable.tsum fun i =>
    (meas_lint (ν := ν) hm.enorm).comp (measurable_const_mul (r i))) hf] with g h
  refine summable_of_enorm (fun i => (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)) h.ne
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, norm_mul, norm_inv, hχ1, inv_one, mul_one, ofReal_norm]
theorem zero_term [ν.IsMulRightInvariant] {κ : Type} [Group κ] (a : κ →* H)
    (hD : IsFundamentalDomain Γ D μ) (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν) (hE1 : ν E = 1)
    (hr : RepsOf Γ N fun p : ι × κ => a p.2 * r p.1) (ha : ∀ j, ∀ u ∈ N, a j * u * (a j)⁻¹ ∈ N)
    {T φ : H → ℂ} (hT : Measurable T) (hTN : ∀ u ∈ N, ∀ g, T (u * g) = T g)
    (hTa : ∀ j g, T (a j * g) = T g) (hφ : Measurable φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C)
    (hφΓ : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (h0 : ∀ g, ∫ e in E, φ (e.1 * g) ∂ν = 0)
    (hL : ∫⁻ g in D, ∑' i, ‖T (r i * g) * φ g‖ₑ ∂μ ≠ ∞) :
    Integrable (fun g => (∑' i, T (r i * g)) * φ g) (μ.restrict D) ∧
      ∫ g in D, (∑' i, T (r i * g)) * φ g ∂μ = 0 := by
  classical
  have := hr.countable
  have : Countable ι := (Prod.mk_left_injective (1 : κ)).countable
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · simp
  have : Countable κ := (Prod.mk_right_injective i0).countable
  obtain ⟨b, b0, bm, bi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have bm' : Measurable fun x => (b x : ℝ≥0∞) := bm.coe_nnreal_ennreal
  set q : H → ℝ≥0∞ := fun h => ∫⁻ x, b (x.1 * h) ∂ν with hq
  have qm : Measurable q := meas_lint bm'
  have qN : ∀ u ∈ N, ∀ h, q (u * h) = q h := fun u hu h => by
    rw [hq]; dsimp only
    rw [← lintegral_mul_right_eq_self (fun x : N => (b (x.1 * h) : ℝ≥0∞)) ⟨u, hu⟩]
    simp only [Subgroup.coe_mul, mul_assoc]
  have q0 : ∀ h, q h ≠ 0 := fun h e => by
    have hc : Continuous fun x : N => x.1 * h := by fun_prop
    replace e := (lintegral_eq_zero_iff (bm'.comp hc.measurable)).1 e
    have : ∀ᵐ x ∂ν, False := e.mono fun x hx => (b0 _).ne' (by simpa using hx)
    rw [eventually_false_iff_eq_bot, ae_eq_bot] at this
    simp [this] at hE1
  set Q : H → ℝ≥0∞ := fun h => ∑' j, q (a j * h) with hQ
  have Qm : Measurable Q := Measurable.tsum fun j => qm.comp (measurable_const_mul _)
  have QN : ∀ u ∈ N, ∀ h, Q (u * h) = Q h := fun u hu h => tsum_congr fun j => by
    rw [← qN _ (ha j u hu) (a j * h)]; simp only [mul_assoc, inv_mul_cancel_left]
  have Qa : ∀ j h, Q (a j * h) = Q h := fun j h => by
    rw [hQ]; dsimp only
    rw [← (Equiv.mulRight j).tsum_eq fun j => q (a j * h)]
    simp only [Equiv.coe_mulRight, map_mul, mul_assoc]
  have Q0 : ∀ h, Q h ≠ 0 := fun h e => q0 _ (ENNReal.tsum_eq_zero.1 e 1)
  have hfin : ∫⁻ g in D, ∑' p : ι × κ, q (a p.2 * r p.1 * g) ∂μ ≠ ∞ := by
    rw [hq, unfold_lint hD hE hE1 hr bm']; exact (bi.trans ENNReal.one_lt_top).ne
  have hae := ae_lt_top (Measurable.tsum fun p : ι × κ =>
    qm.comp (measurable_const_mul (a p.2 * r p.1))) hfin
  let Tk : ℕ → H → ℂ := fun k h => if ‖T h‖ ≤ k * (Q h).toReal then T h else 0
  have Tm : ∀ k, Measurable (Tk k) := fun k =>
    Measurable.ite (measurableSet_le hT.norm (Qm.ennreal_toReal.const_mul _)) hT measurable_const
  have Tb : ∀ k h, ‖Tk k h / (Q h).toReal‖ ≤ k := fun k h => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine div_le_of_le_mul₀ ENNReal.toReal_nonneg (Nat.cast_nonneg k) ?_
    dsimp only [Tk]; split_ifs with h
    · exact h
    · rw [norm_zero]; positivity
  have Tle : ∀ k h, ‖Tk k h‖ ≤ ‖T h‖ := fun k h => by
    dsimp only [Tk]; split_ifs <;> simp
  have key : ∀ k, ∫ g in D, (∑' i, Tk k (r i * g)) * φ g ∂μ = 0 := fun k => by
    have bi' : Integrable (fun h => ((b h : ℝ) : ℂ)) μ := by
      refine Integrable.ofReal ⟨bm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
      simpa [hasFiniteIntegral_iff_enorm] using bi.trans ENNReal.one_lt_top
    have m2 : Measurable fun h => Tk k h / (Q h).toReal :=
      (Tm k).div (Complex.measurable_ofReal.comp Qm.ennreal_toReal)
    have U := unfold_int (χ := fun _ => 1) hD hE hE1 hr
      (m := fun h => ((b h : ℝ) : ℂ) * (Tk k h / (Q h).toReal))
      ((Complex.measurable_ofReal.comp bm.coe_nnreal_real).mul m2)
      (bi'.mul_bdd m2.aestronglyMeasurable (ae_of_all _ (Tb k))) measurable_const (by simp) (by simp)
      (by simp) hφ hC hφΓ
    simp only [mul_one, h0, mul_zero, integral_zero, inv_one] at U
    rw [← U]
    refine integral_congr_ae (hae.mono fun g hg => ?_)
    have e1 : ∀ p : ι × κ, ∫ x : N, ((b (x.1 * (a p.2 * r p.1 * g)) : ℝ) : ℂ) *
        (Tk k (x.1 * (a p.2 * r p.1 * g)) / (Q (x.1 * (a p.2 * r p.1 * g))).toReal) ∂ν =
        (q (a p.2 * (r p.1 * g))).toReal * (Tk k (r p.1 * g) / (Q (r p.1 * g)).toReal) := fun p => by
      have hc : Continuous fun x : N => x.1 * (a p.2 * (r p.1 * g)) := by fun_prop
      simp only [Tk, fun x : N => hTN x.1 x.2, fun x : N => QN x.1 x.2, mul_assoc, hTa, Qa]
      rw [integral_mul_const, integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ => NNReal.coe_nonneg _)
        (bm.coe_nnreal_real.comp hc.measurable).aestronglyMeasurable]
      simp [hq]
    simp only [e1]
    congr 1
    simp only [mul_assoc] at hg
    have hQi : ∀ i, Q (r i * g) ≠ ∞ := fun i => by
      rw [ENNReal.tsum_prod'] at hg
      exact ((ENNReal.le_tsum i).trans_lt hg).ne
    rw [Summable.tsum_prod]
    · refine tsum_congr fun i => ?_
      dsimp only
      rw [tsum_mul_right, ← Complex.ofReal_tsum, ← ENNReal.tsum_toReal_eq
        fun j => ne_top_of_le_ne_top (hQi i) (ENNReal.le_tsum (f := fun j => q (a j * (r i * g))) j)]
      exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨Q0 _, hQi i⟩))).symm
    · refine ((ENNReal.summable_toReal hg.ne).mul_right (k : ℝ)).of_norm_bounded fun p => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (Tb k _) ENNReal.toReal_nonneg
  have Gm : Measurable fun g => ∑' i, ‖T (r i * g) * φ g‖ₑ :=
    Measurable.tsum fun i => ((hT.comp (measurable_const_mul _)).mul hφ).enorm
  have Gi := integrable_toReal_of_lintegral_ne_top Gm.aemeasurable hL
  have Ga := ae_lt_top Gm hL
  have bd : ∀ S : H → ℂ, (∀ h, ‖S h‖ ≤ ‖T h‖) → ∀ᵐ g ∂μ.restrict D,
      ‖(∑' i, S (r i * g)) * φ g‖ ≤ (∑' i, ‖T (r i * g) * φ g‖ₑ).toReal := fun S hS =>
    Ga.mono fun g hg => by
      rw [← tsum_mul_right, ← toReal_enorm]
      refine ENNReal.toReal_mono hg.ne (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_))
      rw [enorm_mul, enorm_mul]
      exact mul_le_mul_left (by simpa only [enorm_le_iff_norm_le] using hS _) _
  have ms : ∀ S : H → ℂ, Measurable S →
      AEStronglyMeasurable (fun g => (∑' i, S (r i * g)) * φ g) (μ.restrict D) := fun S hS =>
    ((Measurable.tsum fun i => hS.comp (measurable_const_mul _)).mul hφ).aestronglyMeasurable
  refine ⟨Gi.mono' (ms T hT) (bd T fun _ => le_rfl), ?_⟩
  have lim := tendsto_integral_of_dominated_convergence _ (fun k => ms _ (Tm k)) Gi
    (fun k => bd _ (Tle k)) (f := fun g => (∑' i, T (r i * g)) * φ g) (by
      filter_upwards [Ga, hae] with g h1 hg
      simp only [← tsum_mul_right]
      refine tendsto_tsum_of_dominated_convergence (bound := fun i => ‖T (r i * g) * φ g‖)
        (summable_of_enorm (fun _ => le_rfl) h1.ne).norm (fun i => ?_) (.of_forall fun k i => ?_)
      · simp only [mul_assoc] at hg
        rw [ENNReal.tsum_prod'] at hg
        have hp : 0 < (Q (r i * g)).toReal :=
          ENNReal.toReal_pos (Q0 _) ((ENNReal.le_tsum i).trans_lt hg).ne
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually_ge_atTop
          ‖T (r i * g)‖] with k hk
        simp only [Tk, if_pos hk]
      · rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right (Tle _ _) (norm_nonneg _))
  simp only [key] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds
end SymplecticTransfer.E6
