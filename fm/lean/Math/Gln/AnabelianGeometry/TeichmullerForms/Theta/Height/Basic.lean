import Gln.AnabelianGeometry.TeichmullerForms.Theta.Height.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Transfer Theta.Embedding Real

theorem eventually_lt_measure {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {P : X → ℕ → Prop} {t : ℝ} (h : t < μ.real {x | ∀ᶠ n in atTop, P x n}) :
    ∀ᶠ n in atTop, t < μ.real {x | P x n} := by
  have := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp <| tendsto_measure_iUnion_atTop (μ := μ)
    (s := fun n => {x | ∀ m ≥ n, P x m}) fun a b hab x hx m hm => hx m (hab.trans hm)
  simp only [eventually_atTop, Set.ofPred_exists] at h
  filter_upwards [this.eventually_const_lt h] with n hn
  exact hn.trans_le (measureReal_mono fun x hx => hx n le_rfl)

theorem le_exp_posLog (x : ℝ) : x ≤ exp (log⁺ x) :=
  (le_exp_log x).trans (exp_le_exp.2 (le_max_right _ _))

theorem posLog_le_of_le_exp {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ exp c) : log⁺ x ≤ c := by
  obtain rfl | hx := hx.eq_or_lt
  · simpa
  exact max_le hc ((log_le_iff_le_exp hx).2 h)

theorem height_nonneg (a : Qbar) : 0 ≤ height a := integral_nonneg fun _ => posLog_nonneg

theorem height_inv (a : Qbar) : height a⁻¹ = height a := by
  rw [eq_comm, ← sub_eq_zero, height, height,
    ← integral_sub (integrable_posLog_abs _) (integrable_posLog_abs _)]
  simpa [posLog_sub_posLog_inv] using integral_log_abs a

theorem height_le_add {a : Qbar} {c : Place → ℝ} {d : Embedding → ℝ} (hc : Integrable c) (hc0 : 0 ≤ c)
    (hd : Integrable d) (hd0 : 0 ≤ d) (hfin : ∀ᵐ w : Place, w.1 ≠ none → w.abs a ≤ exp (c w))
    (hinf : ∀ᵐ σ : Embedding, ‖σ a‖ ≤ exp (c σ.place + d σ)) : height a ≤ (∫ w, c w) + ∫ σ, d σ := by
  let e (w : Place) : ℝ := w.1.elim (d (galois.symm w.2)) 0
  have he0 : ∀ v ≠ none, ∀ σ, e (placeOver v σ) = 0
    | none, h, _ => absurd rfl h
    | some _, _, _ => rfl
  have he : Integrable e := integrable_of_placeOver
    (fun | none => hd | some _ => integrable_const (0 : ℝ)) {none} (by simpa using he0)
  have : ∫ w, e w = ∫ σ, d σ :=
    (hasSum_integral_placeOver he).unique (hasSum_single none fun v hv => by simp [he0 v hv])
  rw [← this, ← integral_add hc he]
  refine integral_mono_ae (integrable_posLog_abs a) (hc.add he) (ae_place_iff.2 ?_)
  rintro (_ | ℓ)
  · exact hinf.mono fun σ => posLog_le_of_le_exp (norm_nonneg _) (add_nonneg (hc0 _) (hd0 _))
  · exact (ae_place_iff.1 hfin (some ℓ)).mono fun σ h =>
      (posLog_le_of_le_exp (apply_nonneg _ _) (hc0 _) (h (Option.some_ne_none ℓ))).trans
        (add_zero _).ge

theorem height_le {a : Qbar} {c : Place → ℝ} {d : Embedding → ℝ} (hc : Integrable c) (hc0 : 0 ≤ c)
    (hd : Integrable d) (hd0 : 0 ≤ d) (hfin : ∀ᵐ w : Place, w.1 ≠ none → w.abs a ≤ exp (c w))
    (hinf : ∀ᵐ σ : Embedding, ‖σ a‖ ≤ exp (d σ)) : height a ≤ (∫ w, c w) + ∫ σ, d σ :=
  height_le_add hc hc0 hd hd0 hfin <| hinf.mono fun _ h =>
    h.trans (exp_le_exp.2 (le_add_of_nonneg_left (hc0 _)))

theorem height_mul_le (a b : Qbar) : height (a * b) ≤ height a + height b := by
  refine (integral_mono (integrable_posLog_abs _)
    ((integrable_posLog_abs a).add (integrable_posLog_abs b)) fun w => ?_).trans_eq
    (integral_add (integrable_posLog_abs a) (integrable_posLog_abs b))
  simpa using posLog_mul

theorem height_add_le (a b : Qbar) : height (a + b) ≤ height a + height b + log 2 := by
  refine (height_le_add ((integrable_posLog_abs a).add (integrable_posLog_abs b))
    (fun _ => add_nonneg posLog_nonneg posLog_nonneg) (integrable_const (log 2))
    (fun _ => log_nonneg one_le_two) (.of_forall fun w hw => ?_) (.of_forall fun σ => ?_)).trans_eq ?_
  · refine (isNonarchimedean_abs hw a b).trans (max_le ?_ ?_) <;>
      exact (le_exp_posLog _).trans (by simp [posLog_nonneg])
  · exact (le_exp_posLog _).trans (by simpa using posLog_norm_add_le (σ a) (σ b))
  · simp [integral_add, integrable_posLog_abs, height]

theorem integrable_posLog_norm (a : Qbar) : Integrable fun σ : Embedding => log⁺ ‖σ a‖ := by
  simpa only [abs_place] using integrable_place (integrable_posLog_abs a)

theorem integral_posLog_norm_le (a : Qbar) : ∫ σ : Embedding, log⁺ ‖σ a‖ ≤ height a := by
  simpa only [abs_place, height] using integral_place_le (integrable_posLog_abs a) fun _ => posLog_nonneg

theorem mul_measure_le_height {a : Qbar} (ha : a ≠ 0) (t : ℝ) :
    t * volume.real {σ : Embedding | ‖σ a‖ ≤ exp (-t)} ≤ height a := by
  obtain ht | ht := le_total t 0
  · exact (mul_nonpos_of_nonpos_of_nonneg ht measureReal_nonneg).trans (height_nonneg a)
  rw [← height_inv]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => posLog_nonneg)
    (integrable_posLog_norm a⁻¹) t).trans (integral_posLog_norm_le _))
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun σ hσ => ?_) ht
  refine show t ≤ max 0 _ from le_max_of_le_right ?_
  rw [map_inv₀, norm_inv, log_inv, le_neg]
  exact (log_le_iff_le_exp (by simpa)).2 hσ

theorem eventually_eq_zero_of_height_le {a : ℕ → Qbar} {H : ℝ} (h : ∀ n, height (a n) ≤ H)
    (h0 : ∃ᵐ σ : Embedding, Tendsto (fun n => σ (a n)) atTop (𝓝 0)) : ∀ᶠ n in atTop, a n = 0 := by
  obtain ⟨t, ht, ht0⟩ := ((((tendsto_const_nhds (x := H)).div_atTop tendsto_id).eventually_lt_const
    (ENNReal.toReal_pos (frequently_ae_iff.1 h0) (measure_ne_top _ _))).and
    (eventually_gt_atTop 0)).exists
  have := eventually_lt_measure (μ := volume) (P := fun (σ : Embedding) n => ‖σ (a n)‖ ≤ exp (-t))
    (ht.trans_le (measureReal_mono fun σ hσ =>
      (tendsto_zero_iff_norm_tendsto_zero.1 hσ).eventually_le_const (exp_pos _)))
  filter_upwards [this] with n hn
  by_contra ha
  exact ((div_lt_iff₀' ht0).1 hn).not_ge ((mul_measure_le_height ha t).trans (h n))

namespace FiniteJointHeight
variable {X Y : Type*} {a b : X → Qbar}

theorem exists_nonneg (h : FiniteJointHeight a) :
    ∃ c : Place → ℝ, Integrable c ∧ 0 ≤ c ∧ ∀ᵐ w : Place, ∀ x, w.abs (a x) ≤ exp (c w) :=
  let ⟨c, hc, h⟩ := h
  ⟨fun w => |c w|, hc.abs, fun _ => abs_nonneg _,
    h.mono fun _ h x => (h x).trans (exp_le_exp.2 (le_abs_self _))⟩

theorem exists_height_le (h : FiniteJointHeight a) : ∃ H, ∀ x, height (a x) ≤ H :=
  let ⟨_, hc, h0, h⟩ := h.exists_nonneg
  ⟨_, fun x => integral_mono_ae (integrable_posLog_abs _) hc <|
    h.mono fun w h => posLog_le_of_le_exp (apply_nonneg _ _) (h0 w) (h x)⟩

theorem const (a : Qbar) : FiniteJointHeight fun _ : X => a :=
  ⟨_, integrable_posLog_abs a, .of_forall fun _ _ => le_exp_posLog _⟩

theorem comp (h : FiniteJointHeight a) (f : Y → X) : FiniteJointHeight fun y => a (f y) :=
  let ⟨c, hc, h⟩ := h
  ⟨c, hc, h.mono fun _ h _ => h _⟩

theorem mul (ha : FiniteJointHeight a) (hb : FiniteJointHeight b) :
    FiniteJointHeight fun x => a x * b x := by
  obtain ⟨c, hc, ha⟩ := ha
  obtain ⟨d, hd, hb⟩ := hb
  refine ⟨c + d, hc.add hd, ?_⟩
  filter_upwards [ha, hb] with w ha hb x
  rw [map_mul, Pi.add_apply, exp_add]
  exact mul_le_mul (ha x) (hb x) (apply_nonneg _ _) (exp_nonneg _)

theorem add (ha : FiniteJointHeight a) (hb : FiniteJointHeight b) :
    FiniteJointHeight fun x => a x + b x := by
  obtain ⟨c, hc, ha⟩ := ha
  obtain ⟨d, hd, hb⟩ := hb
  refine ⟨fun w => log⁺ (w.abs 2) + max (c w) (d w), (integrable_posLog_abs 2).add (hc.sup hd), ?_⟩
  filter_upwards [ha, hb] with w ha hb x
  have ha := (ha x).trans (exp_le_exp.2 (le_max_left (c w) (d w)))
  have hb := (hb x).trans (exp_le_exp.2 (le_max_right (c w) (d w)))
  by_cases hw : w.1 = none
  · have : w.abs 2 = 2 := by
      change chosenAbs w.1 (w.2 2) = 2
      simp [hw, chosenAbs, map_ofNat]
    rw [exp_add, this]
    nlinarith [w.abs.add_le (a x) (b x), le_exp_posLog 2, exp_pos (max (c w) (d w))]
  · exact ((isNonarchimedean_abs hw _ _).trans (max_le ha hb)).trans
      (exp_le_exp.2 (le_add_of_nonneg_left posLog_nonneg))

end FiniteJointHeight

end MainClauses.AnabelianReciprocity.Forms.Theta
