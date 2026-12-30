import Gln.GaussianModel.FiniteCovers.IsolatedValues.Cells.RoundedCells
import Gln.GaussianModel.FiniteCovers.Probes.Basic

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Probes Set Real MeasureTheory Filter Cheapness

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {K Q h ξ ℓ : ℝ} {r : Z → Z} {C w : ℕ}

namespace Cheapness

theorem eventually_pow (K : ℝ) (m : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ ⦃Q : ℝ⦄, 2 ≤ Q → K * Q ^ m ≤ Q ^ C := by
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt K one_lt_two
  filter_upwards [eventually_ge_atTop (j + m)] with C c Q q
  refine (pow_le_pow_right₀ (by linarith) c).trans' ?_
  rw [pow_add]; gcongr; exact l.le.trans (by gcongr)

theorem strip_apply (z : Z) : strip h ξ ℓ z = if Z.pos z ∈ Ioo ξ (ξ + ℓ) then h else 0 := by simp [Motives.constIndicatorProfile, indicator]

theorem open_strip (p : 0 < h) (ξ ℓ) : IsOpenProfile (strip h ξ ℓ : Z → ℝ) := Cells.isOpenProfile_strip p.le ..

theorem mass_strip (l : 0 < ℓ) : mass (strip h ξ ℓ : Z → ℝ) = h * ℓ := (Cells.mass_strip (by linarith)).trans (by ring)

variable (P) in
theorem fibred (p : 0 < h) (l : 0 < ℓ) (m : h * ℓ < w) (ξ) : Fibred (P.K w) (strip h ξ ℓ) w P.IsSubspaceOfW :=
  P.fibred (open_strip p ..) ((mass_strip l).trans_lt m)

theorem integrable_strip (p : 0 < h) : Integrable fun z => Z.exp z * strip h ξ ℓ z := by
  simp only [strip, Motives.constIndicatorProfile, ← indicator_mul_right _ Z.exp]
  exact (((Z.continuous_exp.mul continuous_const).continuousOn.integrableOn_compact (Z.isCompact_preimage_pos isCompact_Icc)).mono_set
    (preimage_mono Ioo_subset_Icc_self)).integrable_indicator (Z.measurable_pos measurableSet_Ioo)

variable (Z) in
theorem comass_mem (p : 0 < h) (l : 0 < ℓ) (ξ) : comass (strip h ξ ℓ : Z → ℝ) ∈ Icc (exp ξ * (h * ℓ)) (exp (ξ + ℓ) * (h * ℓ)) := by
  have i := (open_strip (Z := Z) p ξ ℓ).profile.integrable
  simp only [← mass_strip (Z := Z) (ξ := ξ) l, mass, ← integral_const_mul]
  refine ⟨integral_mono (i.const_mul _) (integrable_strip p) fun z => ?_, integral_mono (integrable_strip p) (i.const_mul _) fun z => ?_⟩ <;>
    simp only [strip_apply, Flow.exp] <;> split_ifs with m
  exacts [by grw [m.1.le], by simp, by grw [m.2.le], by simp]

theorem energy_le (k : 0 ≤ K) (p : 0 < h) (l : 0 < ℓ) : K * h ^ 2 * exp ξ * ℓ * log (2 / ℓ) ≤ 2 * K * h / ℓ * comass (strip h ξ ℓ : Z → ℝ) := by
  grw [← (comass_mem Z p l ξ).1, log_le_self (by positivity)]
  exact le_of_eq (by ring)

theorem thin (q : 1 ≤ Q) (hh : h ∈ Ioc 0 (Q ^ C)⁻¹) (hl : ℓ ∈ Icc Q⁻¹ (1 / 2)) : ℓ ∈ Ioc 0 1 ∧ h * ℓ < 1 :=
  ⟨⟨hl.1.trans_lt' (by positivity), by linarith [hl.2]⟩, by nlinarith [hh.1, hl.2, hh.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ q))]⟩

theorem small (q : 0 < Q) (k : 0 ≤ K) (big : 2 * K * Q ^ 2 ≤ Q ^ C) (hh : h ≤ (Q ^ C)⁻¹) (hl : Q⁻¹ ≤ ℓ) : 2 * K * h / ℓ ≤ Q⁻¹ :=
  calc _ ≤ 2 * K * (Q ^ C)⁻¹ / Q⁻¹ := by gcongr
    _ ≤ _ := by field_simp; linarith

theorem eventually_strip_isTestProfile_of_energy [Linear Z] (H : HasNoDiffusionPart P.energy P.ι) : ∀ᶠ C : ℕ in atTop, ∀ ⦃Q h ℓ η : ℝ⦄ (ξ : ℝ), 2 ≤ Q → η ≤ 1 / 2 → ℓ ∈ Icc Q⁻¹ η →
    h ∈ Ioc 0 (Q ^ C)⁻¹ → P.IsTestProfile (strip h ξ ℓ) ξ η := by
  obtain ⟨K, k, e⟩ := H.strip_le
  filter_upwards [eventually_pow (2 * K) 2, eventually_ne_atTop 0] with C big ne Q h ℓ η ξ q half hl hh
  have l := (thin (by linarith) hh ⟨hl.1, hl.2.trans half⟩).1
  have o := open_strip (Z := Z) hh.1 ξ ℓ
  refine ⟨o, (mul_pos hh.1 l.1).trans_eq (mass_strip l.1).symm, half, fun z => ?_, ?_⟩
  · have := hh.2.trans (inv_anti₀ (by positivity) (le_self_pow₀ (by linarith) ne))
    simp only [strip_apply, mem_Ioo, mem_Icc, mem_Ioc] at hl hh ⊢; clear e big o; grind
  · have := e 1 h ξ ℓ 1 hh.1 l le_rfl (by simp) (by simp)
    rw [one_mul, mul_one] at this
    exact this.trans (ENNReal.ofReal_le_ofReal ((energy_le k.le hh.1 l.1).trans (mul_le_mul_of_nonneg_right
      ((small (by positivity) k.le (big q) hh.2 hl.1).trans (hl.1.trans hl.2)) (comass_nonneg o.profile))))

end Cheapness

theorem Bounds.basic (b : Bounds Q w h ξ ℓ) : 0 < h ∧ ℓ ∈ Ioc 0 1 ∧ h * ℓ < w :=
  have q := inv_pos.2 ((exp_pos _).trans_le b.pos)
  ⟨q.trans_le b.thick.1, ⟨q.trans_le b.length.1, by linarith [b.length.2]⟩, by linarith [b.width.1]⟩

namespace HasCells
variable (c : HasCells P r K) (s : Stepwise r) (k : 0 ≤ K)
include c s k

theorem ht_le (N : Z → L.Sub Unit) (n : ∀ z, P.ConstW (N z)) (p : 0 < h) (l : ℓ ∈ Ioc 0 1) (m : h * ℓ < w) (ξ) :
    letI Y := cellwise (P.K w) (strip h ξ ℓ) fun z => N (r z)
    Bdl Y ∧ ht Y ≤ comass (strip h ξ ℓ : Z → ℝ) * (1 - sh (P.K w (strip h ξ ℓ)) Y + ℓ + 2 * K * h / ℓ) := by
  obtain ⟨ι, t, U, part, const, e⟩ := c (ξ := ξ) p l
  have l0 := l.1
  have f := fibred P p l0 m ξ
  have o := f.profile
  have : 0 ≤ log (2 / ℓ) := by linarith [half_le_log l]
  refine (P.ht_cellwise_le o ((mass_strip l0).trans_lt m) (s.comp N) (fun _ => n _) part
    (fun i _ z a z' b _ _ => congrArg N (const i z a z' b)) (by positivity) e).imp_right fun le => le.trans ?_
  have i := ((s.comp fun z => rk (N z)).integrable o.profile.integrable).const_mul (exp ξ)
  have A : ∫ z, Z.exp z * strip h ξ ℓ z * (1 - rk (N (r z))) ≤ ∫ z, Z.exp z * strip h ξ ℓ z - exp ξ * (strip h ξ ℓ z * rk (N (r z))) := by
    refine integral_mono ((s.comp fun z => 1 - rk (N z)).integrable (integrable_strip p)) ((integrable_strip p).sub i) fun z => ?_
    simp only [strip_apply, Flow.exp]; split_ifs with m
    · nlinarith [exp_lt_exp.2 m.1, mul_nonneg p.le (rk_nonneg (N (r z)))]
    · simp
  have S := f.sh_cellwise (s.comp N) fun _ => (n _).2
  rw [meanOver, mass_strip l0, eq_div_iff (by positivity)] at S
  rw [integral_sub (integrable_strip p) i, integral_const_mul, ← S, ← comass] at A
  have B : (1 - ℓ) * comass (strip h ξ ℓ : Z → ℝ) ≤ exp ξ * (h * ℓ) :=
    (mul_le_mul (one_sub_le_exp_neg ℓ) (comass_mem Z p l0 ξ).2 (comass_nonneg o.profile) (exp_pos _).le).trans_eq
      (by rw [← mul_assoc, ← exp_add]; simp)
  grw [A, div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.cast_pos.1 f.pos)), energy_le (Z := Z) k p l0]
  generalize cellwise (P.K w) _ _ = Y
  nlinarith [mul_le_mul_of_nonneg_left B (sh_nonneg (P.K w (strip h ξ ℓ)) Y),
    mul_le_mul_of_nonneg_left (sh_le_one (P.K w (strip h ξ ℓ)) Y) (mul_nonneg l0.le (comass_nonneg o.profile))]

theorem isBoundedTestFunction_comp (Φ : Z → L.SubspaceFlag) (n : ∀ z, (Φ z).In P.ConstW) (big : 2 * K * Q ^ 2 ≤ Q ^ C) : IsBoundedTestFunction P C Q ξ fun z => Φ (r z) := by
  intro w h ℓ hw hh hl
  have q := hw.1.trans hw.2
  obtain ⟨l, m⟩ := thin q hh hl
  have f := fibred P hh.1 l.1 (m.trans_le hw.1) ξ
  refine ⟨_, (dist_self _).trans_le (by positivity), fun t => ?_⟩
  rw [Jets.rk_def, f.val_cellFlag ⟨s.comp Φ, fun _ t => (n _ t).2⟩]
  exact (c.ht_le s k (Φ · t) (n · t) hh.1 l (m.trans_le hw.1) ξ).imp_right fun le => le.trans
    (mul_le_mul_of_nonneg_left (by grw [small (by positivity) k big hh.2 hl.1]) (comass_nonneg f.profile.profile))

theorem ht_le_pow (N : Z → L.Sub Unit) (n : ∀ z, P.ConstW (N z)) (b : Bounds Q w h ξ ℓ) :
    letI Y := cellwise (P.K w) (strip h ξ ℓ) fun z => N (r z)
    Bdl Y ∧ ht Y ≤ 6 * (K + 1) * Q ^ 4 := by
  obtain ⟨p, l, m⟩ := b.basic
  have q : 1 ≤ Q := (one_le_exp (abs_nonneg _)).trans b.pos
  refine (c.ht_le s k N n p l m ξ).imp_right fun le => le.trans ?_
  obtain ⟨l0, l1⟩ := l
  have := comass_nonneg (open_strip (Z := Z) p ξ ℓ).profile
  have A : comass (strip h ξ ℓ : Z → ℝ) ≤ Q * 3 * (Q * 1) := by
    grw [(comass_mem Z p l0 ξ).2, exp_add, le_abs_self ξ, b.pos, l1, b.thick.2, exp_one_lt_three.le, l1]
  have B : 2 * K * h / ℓ ≤ 2 * K * Q / Q⁻¹ := by gcongr; exacts [b.thick.2, b.length.1]
  grw [B, ← sh_nonneg, sub_zero, A, l1, div_inv_eq_mul]
  nlinarith [pow_le_pow_right₀ q (show 2 ≤ 4 by norm_num)]

end HasCells

theorem IsBoundedTestFunction.truncatedHeightBoundPrice_cellFlag {C w : ℕ} {Q ξ h ℓ σ b : ℝ} {τ : Z → L.SubspaceFlag} (k : IsBoundedTestFunction P C Q ξ τ) (c : CellIn P.IsSubspaceOfW τ) (n : ∀ z, ‖τ z‖ ^ 2 ≤ σ)
    (hw : (w : ℝ) ∈ Icc 1 Q) (hh : h ∈ Ioc 0 (Q ^ C)⁻¹) (hl : ℓ ∈ Icc Q⁻¹ (1 / 2)) (hb : 1 ≤ b) :
    P.TruncatedHeightBoundPrice w (strip h ξ ℓ) b (σ / b + 2 * b * ℓ) (cellFlag (P.K w) (strip h ξ ℓ) τ) := by
  obtain ⟨⟨l, -⟩, m⟩ := thin (hw.1.trans hw.2) hh hl
  have f := fibred P hh.1 l (m.trans_le hw.1) ξ
  have c0 := comass_nonneg f.profile.profile
  have σ0 := (sq_nonneg _).trans (n 1)
  have norm := (f.norm_cellFlag c).trans_le (meanOver_le f.profile ((mul_pos hh.1 l).trans_eq (mass_strip l).symm) (c.stepwise.comp (‖·‖ ^ 2))
    (.of_forall fun z _ => n z))
  obtain ⟨z, d, H⟩ := k hw hh hl
  generalize cellFlag (P.K w) (strip h ξ ℓ) τ = y at *
  have s : Score fun x => max (min x b) (-b) := (Score.max _).comp (.min _)
  refine ⟨z.comp _ s, ?_, lawSupportedIn_comp z s measurableSet_Icc fun x => ⟨le_max_right .., max_le (min_le_right ..) (by linarith)⟩, ?_⟩
  · have A : dist (y.comp _ s) y ≤ ‖y‖ ^ 2 / b := by
      rw [dist_comp, Flag.norm_sq, ← integral_div]
      refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (y.integrable_sq.div_const _) (.of_forall fun x => ?_)
      obtain e | ⟨e, e'⟩ : |max (min x b) (-b) - x| = 0 ∨ |max (min x b) (-b) - x| ≤ |x| ∧ b ≤ |x| := by clear * - hb; grind
      · exact e.trans_le (by positivity)
      · exact e.trans ((le_div_iff₀ (by positivity)).2 (by grw [e', ← sq, sq_abs]))
    have B : dist (y.comp _ s) (z.comp _ s) ≤ dist y z := by
      rw [dist_def, dist_def, integral_joint_comp _ _ s s _]
      exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs
        (.of_forall fun x => (abs_max_sub_max_le_abs ..).trans (abs_inf_sub_inf_le_abs ..))
    grw [dist_triangle_left _ _ (y.comp _ s), A, B, d, norm, hl.1]
    nlinarith
  have e : ℓ + Q⁻¹ ≤ (σ / b + 2 * b * ℓ) / b := by
    grw [le_div_iff₀ (by positivity), hl.1]; linarith [show 0 ≤ σ / b by positivity]
  have e0 : 0 ≤ (σ / b + 2 * b * ℓ) / b := by positivity
  generalize (σ / b + 2 * b * ℓ) / b = ε at e e0
  replace H (t) := (H t).imp_right fun h => h.trans (mul_le_mul_of_nonneg_left (show _ ≤ 1 - rk (z t) + ε by linarith) c0)
  intro t
  obtain e | e | ⟨a, e⟩ := s.cases t
  · rw [comp_apply_bot _ _ fun x => not_le.1 (e x)]
    refine (Degrees.closed _).mem_of_tendsto ((Jets.continuous_val.tendsto _).comp z.tendsto_atTop) (.of_forall fun t => ⟨(H t).1, (H t).2.trans ?_⟩)
    gcongr; exact bot_le
  · rw [comp_apply_top _ _ e]
    exact ⟨Bdl.top, (show ht (⊤ : L.Sub Unit) = 0 by simp).trans_le (mul_nonneg c0 (add_nonneg (sub_nonneg.2 (Jets.rk_le_one _)) e0))⟩
  · rw [comp_apply _ _ e]; exact H a

end FiniteCoverTheory.Isolation
