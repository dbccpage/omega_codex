import Gln.GaussianModel.FiniteCovers.Averages.VariationalPrinciple

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set GaussianFoundations.Places Filter Topology GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Motives.Averages (IsGain IsSteps)
open GaussianFoundations.SlidingFunctions.Averages (sqMeasurable_step bddReal_excess bddReal_spread integrates_spread summable_integral_spread bddReal_sumRampPairing)
open scoped ENNReal

structure MarkedPlaceFamily (L : Lin) [World L] [Sheaves L] [Places L] (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  [finite : IsFiniteMeasure μ]
  place : Ω → L.Place
  order : Ω → ℝ
  scale : ℝ
  pos : 0 < scale
  measurable_place : Measurable place
  measurable_order : Measurable order
  regular : ∀ᵐ ω ∂μ, RegularPlace (place ω) ∧ 0 < order ω
  integralStrengthLeBudget {δ : L.Place → ℝ} : Measurable δ → 0 ≤ δ → Integrable δ → ∫⁻ ω, .ofReal (δ (place ω) / order ω) ∂μ ≤ .ofReal ((∫ v, δ v) / scale)

namespace MarkedPlaceFamily
variable {L : Lin} [World L] [Sheaves L] [Places L] {Ω : Type} [MeasurableSpace Ω] (M : MarkedPlaceFamily L Ω) {m m' : Ω → L.SubspaceFlag} {c : Ω → ℝ} {X : L.Sub Unit}
  {Y z : L.SubspaceFlag}

attribute [instance] finite
attribute [fun_prop] measurable_place MarkedPlaceFamily.measurable_order

def resp (m : Ω → L.SubspaceFlag) (y : L.SubspaceFlag) : ℝ := ∫ ω, response (M.place ω) (M.order ω) (m ω) y ∂M.μ

def gain (m : Ω → L.SubspaceFlag) (y : L.SubspaceFlag) : ℝ := M.resp m y - y.height.toReal / M.scale

@[irreducible] def avg (m : Ω → L.SubspaceFlag) : L.SubspaceFlag := Classical.epsilon (IsAverage (M.gain m))

theorem ae_place {P : L.Place → Prop} (h : ∀ᵐ v, P v) : ∀ᵐ ω ∂M.μ, P (M.place ω) := by
  obtain ⟨N, l, n, z⟩ := exists_measurable_superset_of_null h
  have e : N.indicator (fun _ => (1 : ℝ)) =ᵐ[volume] 0 := indicator_meas_zero z
  have k : Measurable (N.indicator fun _ => (1 : ℝ)) := measurable_const.indicator n
  have := M.integralStrengthLeBudget k (indicator_nonneg (by simp)) ((integrable_zero ..).congr e.symm)
  rw [integral_eq_zero_of_ae e, zero_div, ENNReal.ofReal_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff (by fun_prop)] at this
  filter_upwards [this, M.regular] with ω e r
  by_contra x
  simp [indicator_of_mem (l x), r.2.not_ge] at e

theorem exists_loss {H f} (h : HasTotalLengthLeCost (L := L) H f) : ∃ δ : Ω → ℝ, Integrable δ M.μ ∧ ∫ ω, δ ω ∂M.μ ≤ H / M.scale ∧
    ∀ᵐ ω ∂M.μ, ∀ N > 0, N / M.order ω * f (M.place ω) N ≤ δ ω := by
  obtain ⟨δ, i, z, b, h⟩ := h
  obtain ⟨γ, g, p, e⟩ := i.aemeasurable.exists_measurable_nonneg z
  have l := M.integralStrengthLeBudget g p (i.congr e)
  have n : 0 ≤ᵐ[M.μ] fun ω => γ (M.place ω) / M.order ω := M.regular.mono fun ω r => div_nonneg (p _) r.2.le
  have k : AEStronglyMeasurable (fun ω => γ (M.place ω) / M.order ω) M.μ := Measurable.aestronglyMeasurable (by fun_prop)
  refine ⟨_, ⟨k, (hasFiniteIntegral_iff_ofReal n).2 (l.trans_lt (by simp))⟩, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae n k]
    exact (ENNReal.toReal_le_of_le_ofReal (div_nonneg (integral_nonneg p) M.pos.le) l).trans
      (div_le_div_of_nonneg_right (integral_congr_ae e ▸ b) M.pos.le)
  · filter_upwards [M.regular, M.ae_place h, M.ae_place e] with ω r h e N q
    rw [div_mul_eq_mul_div, ← e]; exact div_le_div_of_nonneg_right (h r.1 N q) r.2.le

variable (h : BddFlags m)
include h

theorem integrable_resp (z : L.SubspaceFlag) : Integrable (fun ω => response (M.place ω) (M.order ω) (m ω) z) M.μ :=
  (h.response (.const z) M.measurable_place M.measurable_order).integrable

theorem integrable_sumRampPairing (k : BddFlags m') (j : BddReal c) (X) :
    Integrable (fun ω => sumRampPairing (M.place ω) (M.order ω) (c ω) (m ω) (m' ω) X) M.μ :=
  (bddReal_sumRampPairing h k j M.measurable_place M.measurable_order X).integrable

theorem isGain_sum (k : BddFlags m') (j : BddReal c) : IsGain M.scale fun X => ∫ ω, sumRampPairing (M.place ω) (M.order ω) (c ω) (m ω) (m' ω) X ∂M.μ := by
  have I := integrable_sumRampPairing M h k j
  have q := M.pos
  refine ⟨q, by simp [sumRampPairing_bot], fun {X Z} x z => ?_, ?_⟩
  · obtain ⟨δ, d, b, e⟩ := M.exists_loss (cost_lengthBound_sup x z)
    have l := integral_mono_ae ((I X).add (I Z)) (((I (X ⊔ Z)).add (I (X ⊓ Z))).add d) <| by
      filter_upwards [e, M.regular] with ω e o using sumRampPairing_supermodular _ _ _ _ o.2 e
    rw [integral_add' ((I _).add (I _)) d, integral_add' (I _) (I _), integral_add' (I _) (I _)] at l
    grw [b] at l; simp only [sub_div, add_div] at l; linarith
  · obtain ⟨ε, p, l⟩ := exists_pos_mul_lt one_pos (M.μ.real univ)
    refine ⟨⌈∫ ω, |c ω| ∂M.μ⌉₊, _, (summable_integral_spread M.μ h p).add (summable_integral_spread M.μ k p), fun n X Z le => ?_⟩
    have u : Integrable (fun ω => (ε * n + |c ω|) * (rk Z - rk X)) M.μ := BddReal.integrable (by fun_prop)
    have J {m : Ω → L.SubspaceFlag} (k : BddFlags m) := (bddReal_spread k (ε * n)).integrable (μ := M.μ)
    rw [← integral_sub (I Z) (I X), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (u.add ((J h).add (J k))) (.of_forall fun _ => by exact abs_sumRampPairing_sub _ _ _ _ _ le _)).trans ?_
    rw [integral_add' u ((J h).add (J k)), integral_add' (J h) (J k), integral_mul_const, integral_add (integrable_const _) j.abs.integrable,
      integral_const, smul_eq_mul, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_left (by simp) l.le) (Nat.le_ceil _)) (sub_nonneg.2 (rk_mono le))) le_rfl

theorem isGain : IsGain M.scale fun X => M.resp m (ind X) := by simpa only [sumRampPairing_self, resp] using M.isGain_sum h h (.const 0)

theorem integrates_resp (z : L.SubspaceFlag) :
    Integrates (fun t => M.resp m (ind (z t)) - if t ≤ 0 then ∫ ω, (m ω).mean ∂M.μ else 0) (M.resp m z) := by
  have k := h
  have b : Measurable fun x : Ω × ℝ => response (M.place x.1) (M.order x.1) (m x.1) (ind (z x.2)) - if x.2 ≤ 0 then (m x.1).mean else 0 :=
    ((k.1.comp measurable_fst).response ((sqMeasurable_step z).comp measurable_snd) (by fun_prop) (by fun_prop)).sub
      (.ite (measurable_snd measurableSet_Iic) (by fun_prop) measurable_const)
  have j (ω : Ω) := integrates_rampPairing (M.place ω) (M.order ω) (m ω) z
  have i := (integrable_prod_iff (μ := M.μ) (ν := volume) b.aestronglyMeasurable).2 ⟨.of_forall fun ω => (j ω).integrable,
    (BddReal.integrable (f := fun ω => pair z z + (‖m ω‖ ^ 2 + ‖m ω‖ ^ 2)) (by fun_prop)).mono' b.aestronglyMeasurable.norm.integral_prod_right' <|
      .of_forall fun ω => Integrates.abs_le_of_le ⟨(j ω).integrable.norm, rfl⟩
        ((integrates_pair z z).add ((integrates_spread (m ω)).add (integrates_spread (m ω)))) fun t => by
          have k {X Z} (l : X ≤ Z) := abs_sumRampPairing_sub (M.place ω) (M.order ω) 0 (m ω) (m ω) l |t|
          simp only [sumRampPairing_self] at k
          rw [meanOn_apply_eq_mul_rk_add_excess]; split_ifs with h
          · refine le_trans (by simp [abs_sub_comm]) ((k (le_top (a := z t))).trans (add_le_add ?_ le_rfl))
            have := excess_swap z 0 t
            simp [abs_of_nonpos h] at this ⊢; linarith [excess_nonneg 0 z (-t)]
          · exact le_trans (by simp [← sumRampPairing_self _ _ _ ⊥, sumRampPairing_bot]) ((k (bot_le (a := z t))).trans (by simp [abs_of_pos (not_le.1 h)]))⟩
  refine Integrates.congr ⟨i.integral_prod_right, (integral_prod_symm _ i).symm.trans (integral_prod _ i)⟩ (fun t => ?_) (integral_congr_ae (.of_forall fun ω => (j ω).eq))
  dsimp only; split_ifs
  · rw [integral_sub (integrable_resp M h _) k.mean.integrable, resp]
  · simp [resp]

theorem isAverage_flag : IsAverage (M.gain m) (M.isGain h).flag := by
  have e : (M.isGain h).flag.mean = ∫ ω, (m ω).mean ∂M.μ := by simp [IsGain.mean_flag, resp]
  have I (z) := M.integrates_resp h z
  rw [← e] at I
  have b := (M.isGain h).bundle_flag
  have i := (((I (M.isGain h).flag).sub (integrates_pair (M.isGain h).flag (M.isGain h).flag)).mul M.scale).congr (g := fun t => ht ((M.isGain h).flag t))
    (fun t => by rw [(M.isGain h).meanOn_step t]; simp [mul_div_cancel₀ _ M.pos.ne']) rfl
  have f : (M.isGain h).flag.height ≠ ∞ := by simpa only [Flag.height, eht_eq_ofReal_of_finiteHeight (b _)] using i.integrable.lintegral_lt_top.ne
  refine ⟨f, fun {z} f => ?_, by simp [gain, (integrates_ht f).unique i fun _ => rfl, M.pos.ne']⟩
  have i := (integrates_pair (M.isGain h).flag z).add ((integrates_ht f).mul M.scale⁻¹)
  rw [gain, sub_le_iff_le_add, div_eq_inv_mul, ← i.eq, ← (I z).eq]
  refine integral_mono_ae (I z).integrable i.integrable ((ae_finiteHeight f).mono fun t b => ?_)
  have := (M.isGain h).le_meanOn b
  rw [div_eq_inv_mul] at this; dsimp only; linarith

theorem isAverage : IsAverage (M.gain m) (M.avg m) := by unfold avg; exact Classical.epsilon_spec ⟨_, M.isAverage_flag h⟩

theorem avg_eq_of (k : IsAverage (M.gain m) Y) : M.avg m = Y := (M.isAverage h).unique k fun _ _ => rfl

theorem avg_eq : M.avg m = (M.isGain h).flag := M.avg_eq_of h (M.isAverage_flag h)

theorem isSteps : IsSteps M.scale (fun X => M.resp m (ind X)) (M.avg m) := M.avg_eq h ▸ (M.isGain h).isSteps

theorem avg_eq_of_steps (k : IsSteps M.scale (fun X => M.resp m (ind X)) Y) : M.avg m = Y := (M.avg_eq h).trans ((M.isGain h).eq_flag k).symm

theorem bundle_average (t) : Bdl (M.avg m t) := (M.isSteps h t).1

theorem resp_step (t) : M.resp m (ind (M.avg m t)) = (M.avg m).meanOn (M.avg m t) + ht (M.avg m t) / M.scale := by
  rw [M.avg_eq h]; exact (M.isGain h).meanOn_step t

theorem mean_eq : (M.avg m).mean = ∫ ω, (m ω).mean ∂M.μ := by simp [M.avg_eq h, IsGain.mean_flag, resp]

end MarkedPlaceFamily
end FiniteCoverTheory
