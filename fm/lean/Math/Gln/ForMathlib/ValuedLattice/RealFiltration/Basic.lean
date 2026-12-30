import Gln.ForMathlib.ValuedLattice.Basic

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] {s : ℝ → L}

theorem Antitone.tendsto_nhdsLT_iInf (hs : Antitone s) (a : ℝ) :
    Tendsto s (𝓝[<] a) (𝓝 (⨅ b ∈ Iio a, s b)) := by
  rw [← tendsto_comp_coe_Iio_atTop, iInf_subtype']
  exact tendsto_atTop_iInf (hs.comp_monotone (Subtype.mono_coe _))

theorem Antitone.eq_iInf_of_tendsto (hs : Antitone s) {a : ℝ} (h : Tendsto s (𝓝[<] a) (𝓝 (s a))) :
    s a = ⨅ b ∈ Iio a, s b :=
  tendsto_nhds_unique h (hs.tendsto_nhdsLT_iInf a)

theorem Antitone.countable_not_continuousAt_of_val (hs : Antitone s) :
    {a | ¬ContinuousAt s a}.Countable := by
  have dist_eq (a b : ℝ) : dist (s b) (s a) = dist (val (s b)) (val (s a)) :=
    dist_eq_dist_val ((le_total a b).imp (hs ·) (hs ·))
  have continuousAt_iff (a : ℝ) : ContinuousAt s a ↔ ContinuousAt (val ∘ s) a := by
    simp only [Metric.continuousAt_iff', dist_eq, Function.comp_apply]
  simpa only [continuousAt_iff] using (val_mono.comp_antitone hs).countable_not_continuousAt

theorem Antitone.stronglyMeasurable_of_val (hs : Antitone s) : StronglyMeasurable s :=
  .of_countable_not_continuousAt hs.countable_not_continuousAt_of_val

namespace MetricLattice

noncomputable def layerCakeIntegrand (χ : L → ℝ) (s : ℝ → L) (a : ℝ) : ℝ :=
  χ (s a) - χ (if a ≤ 0 then ⊤ else ⊥)

theorem _root_.Real.integrable_indicator_Ioc_const (p q m : ℝ) :
    Integrable ((Ioc p q).indicator fun _ => m) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

theorem _root_.MeasureTheory.Integrable.mul_measureReal_le_integral {α : Type*} [MeasureSpace α]
    {f : α → ℝ} (hf : Integrable f) (nonneg : ∀ a, 0 ≤ f a) {t : Set α} (ht : MeasurableSet t)
    (finite : volume t ≠ ⊤) {c : ℝ} (le : ∀ a ∈ t, c ≤ f a) : c * volume.real t ≤ ∫ a, f a :=
  (setIntegral_ge_of_const_le_real ht finite le hf.integrableOn).trans
    (setIntegral_le_integral hf (.of_forall nonneg))

theorem abs_layerCakeIntegrand_val (a : ℝ) :
    |layerCakeIntegrand val s a| = if a ≤ 0 then relVal ⊤ (s a) else relVal (s a) ⊥ := by
  split_ifs <;>
    simp [layerCakeIntegrand, relVal, abs_of_nonpos, val_mono le_top, val_nonneg, val_bot, *]

theorem antitone_ite_nonpos : Antitone fun a : ℝ => if a ≤ 0 then (⊤ : L) else ⊥ :=
  fun a b le => by grind [le_top, bot_le]

theorem _root_.Antitone.integrable_pow_mul_layerCakeIntegrand (hs : Antitone s) (n : ℕ) {g : ℝ → ℝ}
    (hg : Integrable g) (le : ∀ᶠ a in atBot ⊔ atTop, |a ^ n * layerCakeIntegrand val s a| ≤ g a) :
    Integrable fun a => a ^ n * layerCakeIntegrand val s a := by
  have locally : LocallyIntegrable (layerCakeIntegrand val s) :=
    (val_mono.comp_antitone hs).locallyIntegrable.sub
      (val_mono.comp_antitone antitone_ite_nonpos).locallyIntegrable
  exact (locally.continuous_mul (continuous_pow n)).integrable_of_isBigO_cocompact
    (.of_norm_eventuallyLE (by rwa [cocompact_eq_atBot_atTop])) (hg.integrableAtFilter _)

end MetricLattice

variable (L) in
structure RealFiltration where
  step : ℝ → L
  antitone_step : Antitone step
  iInf_le_step : ∀ a, ⨅ b ∈ Iio a, step b ≤ step a
  integrable_mul : Integrable fun a => a * layerCakeIntegrand val step a

theorem Antitone.integrable_mul_of_abs_le (anti : Antitone s) {g : ℝ → ℝ} (hg : Integrable g)
    (le : ∀ᶠ a in atBot ⊔ atTop, |a * layerCakeIntegrand val s a| ≤ g a) :
    Integrable fun a => a * layerCakeIntegrand val s a := by
  simpa using anti.integrable_pow_mul_layerCakeIntegrand 1 hg (by simpa using le)

theorem Antitone.integrable_mul_of_mem_uIcc (anti : Antitone s) (x y : RealFiltration L)
    (between : ∀ a, s a ∈ uIcc (x.step a) (y.step a)) :
    Integrable fun a => a * layerCakeIntegrand val s a := by
  have mass_le (a) : |layerCakeIntegrand val s a| ≤
      |layerCakeIntegrand val x.step a| + |layerCakeIntegrand val y.step a| := by
    simp only [abs_layerCakeIntegrand_val]
    split_ifs
    · exact (relVal_mono le_rfl (between a).1).trans (relVal_inf_le ..)
    · simpa [relVal, val_bot] using (val_mono (between a).2).trans (val_sup_le ..)
  exact anti.integrable_mul_of_abs_le (x.integrable_mul.abs.add y.integrable_mul.abs)
    (.of_forall fun a => by grw [abs_mul, mass_le, mul_add, Pi.add_apply, abs_mul, abs_mul])

namespace RealFiltration

noncomputable def ofInt {s : ℤ → L} (anti : Antitone s) {m n : ℤ} (top : s m = ⊤) (bot : s n = ⊥) :
    RealFiltration L where
  step a := s ⌈a⌉
  antitone_step := anti.comp_monotone Int.ceil_mono
  iInf_le_step a :=
    have ⟨b, lt_b, b_lt⟩ := exists_between (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one a))
    iInf₂_le_of_le b b_lt (anti (Int.le_ceil_iff.2 lt_b))
  integrable_mul := by
    refine (anti.comp_monotone Int.ceil_mono).integrable_mul_of_abs_le (integrable_zero ..) ⟨?_, ?_⟩
    · filter_upwards
        [tendsto_ceil_atBot.eventually_le_atBot m, eventually_le_atBot 0] with a low nonpos
      simp [layerCakeIntegrand, nonpos, eq_top_mono (anti low) top]
    · filter_upwards
        [tendsto_ceil_atTop.eventually_ge_atTop n, eventually_gt_atTop 0] with a high pos
      simp [layerCakeIntegrand, pos.not_ge, eq_bot_mono (anti high) bot]

theorem step_injective : Function.Injective (step : RealFiltration L → ℝ → L) :=
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp

@[ext] theorem ext {x y : RealFiltration L} (h : ∀ a, x.step a = y.step a) : x = y :=
  step_injective (funext h)

theorem integrable_layerCakeIntegrand_val (x : RealFiltration L) :
    Integrable (layerCakeIntegrand val x.step) := by
  have far : ∀ᶠ a : ℝ in atBot ⊔ atTop, 1 ≤ |a| :=
    (tendsto_abs_atBot_atTop.sup tendsto_abs_atTop_atTop).eventually_ge_atTop 1
  simpa using x.antitone_step.integrable_pow_mul_layerCakeIntegrand 0 x.integrable_mul.abs <|
    far.mono fun a le => by simpa using le_mul_of_one_le_left (abs_nonneg _) le

theorem integrable_layerCakeIntegrand (x : RealFiltration L) {χ : L → ℝ} {C : ℝ≥0}
    (lipschitz : LipschitzWith C χ) : Integrable (layerCakeIntegrand χ x.step) := by
  have measurable {s : ℝ → L} (hs : Antitone s) : AEStronglyMeasurable (χ ∘ s) :=
    (lipschitz.continuous.comp_stronglyMeasurable hs.stronglyMeasurable_of_val).aestronglyMeasurable
  refine (x.integrable_layerCakeIntegrand_val.abs.const_mul C).mono'
    ((measurable x.antitone_step).sub (measurable antitone_ite_nonpos))
    (.of_forall fun a => (lipschitz.dist_le_mul ..).trans_eq ?_)
  rw [abs_layerCakeIntegrand_val]
  split_ifs <;> simp [relVal_eq_dist, dist_comm]

theorem step_eq_iInf (x : RealFiltration L) (a : ℝ) : x.step a = ⨅ b ∈ Iio a, x.step b :=
  (x.iInf_le_step a).antisymm' (le_iInf₂ fun _ lt => x.antitone_step lt.le)

theorem tendsto_step_nhdsLT (x : RealFiltration L) (a : ℝ) :
    Tendsto x.step (𝓝[<] a) (𝓝 (x.step a)) := by
  rw [x.step_eq_iInf a]
  exact x.antitone_step.tendsto_nhdsLT_iInf a

theorem tendsto_step_nhdsGT (x : RealFiltration L) (a : ℝ) :
    Tendsto x.step (𝓝[>] a) (𝓝 (⨆ b ∈ Ioi a, x.step b)) := by
  have anti : Antitone fun b : Ioi a => x.step b := fun _ _ h => x.antitone_step h
  rw [← tendsto_comp_coe_Ioi_atBot, iSup_subtype']
  exact tendsto_atTop_iSup anti.dual_left

def ofValEqSum {ι : Type*} [Fintype ι] (y : ι → RealFiltration L') (s : ℝ → L)
    (anti : Antitone s) (val_eq : ∀ a, val (s a) = ∑ i, val ((y i).step a))
    (mass_eq : mass L = Fintype.card ι * mass L') : RealFiltration L where
  step := s
  antitone_step := anti
  iInf_le_step a := by
    have left : Tendsto (fun b => val (s b)) (𝓝[<] a) (𝓝 (val (s a))) := by
      simpa only [val_eq] using!
        tendsto_finsetSum _ fun i _ => (continuous_val.tendsto _).comp ((y i).tendsto_step_nhdsLT a)
    exact (eq_of_le_of_val_le (le_iInf₂ fun b hb => anti hb.le) (ge_of_tendsto left
      (eventually_nhdsWithin_of_forall fun b hb => val_mono (iInf₂_le b hb)))).ge
  integrable_mul := by
    simpa [layerCakeIntegrand, val_eq, apply_ite val, val_top, val_bot, mass_eq, ← Finset.mul_sum]
      using integrable_finsetSum .univ fun i _ => (y i).integrable_mul

instance : Max (RealFiltration L) where
  max x y :=
    have anti := x.antitone_step.sup y.antitone_step
    have left (a) :=
      anti.eq_iInf_of_tendsto ((x.tendsto_step_nhdsLT a).sup_nhds (y.tendsto_step_nhdsLT a))
    ⟨_, anti, (left · |>.ge), anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

instance : Min (RealFiltration L) where
  min x y :=
    have anti := x.antitone_step.inf y.antitone_step
    ⟨_, anti, fun a => by simp [iInf_inf_eq, ← step_eq_iInf, -mem_Iio],
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

instance : PartialOrder (RealFiltration L) := .lift step step_injective

instance : Lattice (RealFiltration L) :=
  step_injective.lattice step .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl

theorem le_def {x y : RealFiltration L} : x ≤ y ↔ ∀ a, x.step a ≤ y.step a := Iff.rfl

theorem step_sup (x y : RealFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl

theorem step_inf (x y : RealFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl

theorem step_mem_of_ae (x : RealFiltration L) {K : Set L} (closed : IsClosed K) {a : ℝ}
    (h : ∀ᵐ c, c < a → x.step c ∈ K) : x.step a ∈ K := by
  refine closed.mem_of_frequently_of_tendsto ?_ (x.tendsto_step_nhdsLT a)
  refine (nhdsLT_basis a).frequently_iff.2 fun b hba => ?_
  obtain ⟨c, mem, hc⟩ := (Measure.dense_of_ae h).exists_between hba
  exact ⟨c, hc, mem hc.2⟩

theorem le_of_step_add_le {x y : RealFiltration L} (h : ∀ a, ∀ r > 0, x.step (a + r) ≤ y.step a) :
    x ≤ y := fun a =>
  (le_iInf₂ fun b lt => by simpa using h b _ (sub_pos.2 lt)).trans (y.step_eq_iInf a).ge

noncomputable def lovasz (χ : L → ℝ) (x : RealFiltration L) : ℝ :=
  ∫ a, layerCakeIntegrand χ x.step a

noncomputable def mean (x : RealFiltration L) : ℝ := lovasz val x

theorem mean_sub_mean_eq_integral (x y : RealFiltration L) :
    x.mean - y.mean = ∫ a, (val (x.step a) - val (y.step a)) := by
  simp only [mean, lovasz, ← integral_sub, integrable_layerCakeIntegrand_val]
  simp only [layerCakeIntegrand, sub_sub_sub_cancel_right]

theorem mean_mono : Monotone (mean : RealFiltration L → ℝ) := fun x y h =>
  integral_mono x.integrable_layerCakeIntegrand_val y.integrable_layerCakeIntegrand_val fun a =>
    sub_le_sub_right (val_mono (h a)) _

theorem relVal_step_mul_le (x y : RealFiltration L) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    relVal (x.step (a + r)) (y.step a) * r ≤ x.mean - (x ⊓ y).mean := by
  have integrable : Integrable fun b => relVal (x.step b) (y.step b) := by
    simpa [layerCakeIntegrand] using!
      x.integrable_layerCakeIntegrand_val.sub' (x ⊓ y).integrable_layerCakeIntegrand_val
  have le (b) (mem : b ∈ Icc a (a + r)) :
      relVal (x.step (a + r)) (y.step a) ≤ relVal (x.step b) (y.step b) :=
    relVal_mono (x.antitone_step mem.2) (y.antitone_step mem.1)
  calc _ = relVal (x.step (a + r)) (y.step a) * volume.real (Icc a (a + r)) := by simp [hr]
    _ ≤ ∫ b, relVal (x.step b) (y.step b) := integrable.mul_measureReal_le_integral
        (fun _ => relVal_nonneg ..) measurableSet_Icc measure_Icc_lt_top.ne le
    _ = _ := (mean_sub_mean_eq_integral x (x ⊓ y)).symm

theorem eq_of_le_of_mean_le {x y : RealFiltration L} (h : x ≤ y) (hmean : y.mean ≤ x.mean) :
    x = y := by
  refine h.antisymm (le_of_step_add_le fun a r pos => relVal_nonpos_iff.1 ?_)
  have markov : relVal (y.step (a + r)) (x.step a) * r ≤ 0 :=
    (y.relVal_step_mul_le x a pos.le).trans (by simpa [h])
  exact nonpos_of_mul_nonpos_left markov pos

theorem mean_sup_add_mean_inf (x y : RealFiltration L) :
    (x ⊔ y).mean + (x ⊓ y).mean = x.mean + y.mean := by
  rw [← sub_eq_sub_iff_add_eq_add, mean_sub_mean_eq_integral, mean_sub_mean_eq_integral]
  congr with a
  exact sub_eq_sub_iff_add_eq_add.2 (val_sup_add_val_inf ..)

noncomputable instance : ValuedLattice (RealFiltration L) where
  val := mean
  val_sup_add_val_inf := mean_sup_add_mean_inf
  val_strictMono _ _ lt := lt_of_not_ge fun ge => lt.ne (eq_of_le_of_mean_le lt.le ge)

theorem val_eq_mean (x : RealFiltration L) : val x = x.mean := rfl

def translate (x : RealFiltration L) (c : ℝ) : RealFiltration L :=
  have anti : Antitone (x.step <| · - c) := fun _ _ h => x.antitone_step (sub_le_sub_right h c)
  { step a := x.step (a - c)
    antitone_step := anti
    iInf_le_step a := by
      rw [x.step_eq_iInf (a - c)]
      exact le_iInf₂ fun b (hb : b < a - c) =>
        iInf₂_le_of_le (b + c) (lt_sub_iff_add_lt.1 hb) (by simp)
    integrable_mul := by
      let f := layerCakeIntegrand val x.step
      have moved (a) (far : |c| < |a|) :
          layerCakeIntegrand val (x.step <| · - c) a = f (a - c) := by
        grind [layerCakeIntegrand]
      have moment : Integrable fun a => a * f (a - c) := by
        simpa [← add_mul] using (x.integrable_mul.fun_add
          (x.integrable_layerCakeIntegrand_val.const_mul c)).comp_sub_right c
      exact anti.integrable_mul_of_abs_le moment.abs
        (((tendsto_abs_atBot_atTop.sup tendsto_abs_atTop_atTop).eventually_gt_atTop _).mono
          fun a far => by rw [moved a far]) }

theorem step_translate (x : RealFiltration L) (c a : ℝ) : (x.translate c).step a = x.step (a - c) :=
  rfl

theorem translate_zero (x : RealFiltration L) : x.translate 0 = x := by
  ext a
  rw [step_translate, sub_zero]

theorem translate_translate (x : RealFiltration L) (c d : ℝ) :
    (x.translate c).translate d = x.translate (c + d) := by
  ext a
  simp only [step_translate, sub_sub, add_comm]

theorem translate_le_translate {x y : RealFiltration L} {c d : ℝ} (hxy : x ≤ y) (hcd : c ≤ d) :
    x.translate c ≤ y.translate d :=
  le_def.2 fun a => (le_def.1 hxy (a - c)).trans (y.antitone_step (sub_le_sub_left hcd a))

theorem lovasz_translate {χ : L → ℝ} {x : RealFiltration L}
    (h : Integrable (layerCakeIntegrand χ x.step)) (c : ℝ) :
    lovasz χ (x.translate c) = lovasz χ x + c * (χ ⊤ - χ ⊥) := by
  let box (p q : ℝ) := (Ioc p q).indicator fun _ => χ ⊤ - χ ⊥
  have layer_eq (a : ℝ) : layerCakeIntegrand χ (x.translate c).step a =
      layerCakeIntegrand χ x.step (a - c) + (box 0 c a - box c 0 a) := by
    grind [layerCakeIntegrand, step_translate, Set.indicator]
  have integrable (p q : ℝ) : Integrable (box p q) := Real.integrable_indicator_Ioc_const ..
  have gain : ∫ a, (box 0 c a - box c 0 a) = c * (χ ⊤ - χ ⊥) := by
    rw [integral_sub (integrable 0 c) (integrable c 0)]
    simp [box, integral_indicator measurableSet_Ioc, ← sub_mul]
  calc lovasz χ (x.translate c)
      = (∫ a, layerCakeIntegrand χ x.step (a - c)) + ∫ a, (box 0 c a - box c 0 a) := by
        simp only [lovasz, layer_eq]
        exact integral_add (h.comp_sub_right c) ((integrable 0 c).sub (integrable c 0))
    _ = _ := by rw [integral_sub_right_eq_self, gain, lovasz]

theorem mean_translate (x : RealFiltration L) (c : ℝ) :
    (x.translate c).mean = x.mean + c * mass L := by
  simpa [val_bot] using! lovasz_translate x.integrable_layerCakeIntegrand_val c

theorem le_translate_of_nonneg (x : RealFiltration L) {c : ℝ} (hc : 0 ≤ c) : x ≤ x.translate c :=
  fun a => x.antitone_step (sub_le_self a hc)

theorem translate_neg_le_iff {x y : RealFiltration L} {c : ℝ} :
    x.translate (-c) ≤ y ↔ x ≤ y.translate c := by
  simp only [le_def, step_translate]
  exact ⟨fun le a => by simpa using le (a - c), fun le a => by simpa using le (a + c)⟩

def IsInterleaved (x y : RealFiltration L) (c : ℝ) : Prop :=
  x ∈ Icc (y.translate (-c)) (y.translate c)

namespace IsInterleaved

variable {x y z : RealFiltration L} {c d : ℝ} (h : IsInterleaved x y c)
include h

theorem symm : IsInterleaved y x c := ⟨translate_neg_le_iff.2 h.2, translate_neg_le_iff.1 h.1⟩

theorem mono (le : c ≤ d) : IsInterleaved x y d :=
  Icc_subset_Icc (translate_le_translate le_rfl (neg_le_neg le))
    (translate_le_translate le_rfl le) h

theorem trans (h' : IsInterleaved y z d) : IsInterleaved x z (d + c) := by
  rw [IsInterleaved, neg_add, ← translate_translate, ← translate_translate]
  exact Icc_subset_Icc (translate_le_translate h'.1 le_rfl) (translate_le_translate h'.2 le_rfl) h

end IsInterleaved

theorem isInterleaved_self (x : RealFiltration L) {c : ℝ} (hc : 0 ≤ c) : IsInterleaved x x c :=
  ⟨translate_neg_le_iff.2 (x.le_translate_of_nonneg hc), x.le_translate_of_nonneg hc⟩

noncomputable def indicator (S : L) : RealFiltration L :=
  ofInt (s := fun k => if k ≤ 0 then ⊤ else if k ≤ 1 then S else ⊥) (m := 0) (n := 2)
    (fun k l le => by grind [le_top, bot_le]) rfl rfl

theorem step_indicator (S : L) (a : ℝ) :
    (indicator S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  simp [indicator, ofInt, Int.ceil_le]

theorem lovasz_indicator (χ : L → ℝ) (S : L) : lovasz χ (indicator S) = χ S - χ ⊥ := by
  have hlayer : layerCakeIntegrand χ (indicator S).step =
      (Ioc 0 1).indicator fun _ => χ S - χ ⊥ := by
    ext a
    simp only [layerCakeIntegrand, step_indicator, Set.indicator_apply, mem_Ioc]
    grind
  simp [lovasz, hlayer]

noncomputable instance instZero : Zero (RealFiltration L) := ⟨indicator ⊥⟩

theorem indicator_bot : indicator (⊥ : L) = 0 := rfl

theorem step_zero (a : ℝ) : (0 : RealFiltration L).step a = if a ≤ 0 then ⊤ else ⊥ := by
  rw [← indicator_bot, step_indicator, ite_self]

theorem lovasz_zero (χ : L → ℝ) : lovasz χ (0 : RealFiltration L) = 0 :=
  (lovasz_indicator χ ⊥).trans (sub_self _)

@[simp] theorem mean_zero : (0 : RealFiltration L).mean = 0 := lovasz_zero val

noncomputable def const (c : ℝ) : RealFiltration L := translate 0 c

theorem step_const (c a : ℝ) : (const c : RealFiltration L).step a = if a ≤ c then ⊤ else ⊥ := by
  simp only [const, step_translate, step_zero, sub_nonpos]

theorem const_zero : (const 0 : RealFiltration L) = 0 := translate_zero 0

theorem const_le_iff {x : RealFiltration L} {c : ℝ} : const c ≤ x ↔ ∀ a ≤ c, x.step a = ⊤ :=
  le_def.trans (forall_congr' fun a => by by_cases ha : a ≤ c <;> simp [step_const, ha])

theorem le_const_iff {x : RealFiltration L} {c : ℝ} : x ≤ const c ↔ ∀ a > c, x.step a = ⊥ :=
  le_def.trans (forall_congr' fun a => by by_cases ha : a ≤ c <;> simp [step_const, ha, ← not_le])

noncomputable instance : SMul ℝ≥0 (RealFiltration L) where
  smul t x := if ht : t = 0 then 0 else
    have pos : (0 : ℝ) < t := by positivity
    { step a := x.step (a / t)
      antitone_step _ _ h := x.antitone_step (by gcongr)
      iInf_le_step a := Eq.ge <| by
        rw [x.step_eq_iInf (a / t), ← (OrderIso.divRight₀ _ pos).surjective.iInf_comp]
        simp [div_lt_div_iff_of_pos_right pos]
      integrable_mul := by
        simpa [layerCakeIntegrand, div_le_iff₀ pos, ← mul_assoc, mul_div_cancel₀ _ pos.ne'] using
          (x.integrable_mul.comp_div pos.ne').const_mul t }

theorem step_smul {t : ℝ≥0} (ht : t ≠ 0) (x : RealFiltration L) (a : ℝ) :
    (t • x).step a = x.step (a / t) :=
  congrArg (step · a) (dif_neg ht)

protected theorem zero_smul (x : RealFiltration L) : (0 : ℝ≥0) • x = 0 := dif_pos rfl

protected theorem one_smul (x : RealFiltration L) : (1 : ℝ≥0) • x = x := by
  ext a
  simp [step_smul]

protected theorem smul_zero (t : ℝ≥0) : t • (0 : RealFiltration L) = 0 := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact RealFiltration.zero_smul 0
  ext a
  simp only [step_smul ht.ne', step_zero, div_le_iff₀ (NNReal.coe_pos.2 ht), zero_mul]

protected theorem mul_smul (s t : ℝ≥0) (x : RealFiltration L) : (s * t) • x = s • t • x := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [zero_mul, RealFiltration.zero_smul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [mul_zero, RealFiltration.zero_smul, RealFiltration.smul_zero]
  ext a
  simp [step_smul, hs, ht, div_div]

theorem lovasz_smul (χ : L → ℝ) (t : ℝ≥0) (x : RealFiltration L) :
    lovasz χ (t • x) = t * lovasz χ x := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [RealFiltration.zero_smul, lovasz_zero]
  have t_pos : (0 : ℝ) < t := by positivity
  have layer_smul (a : ℝ) : layerCakeIntegrand χ (t • x).step a =
      layerCakeIntegrand χ x.step (a / t) := by
    simp only [layerCakeIntegrand, step_smul ht, div_le_iff₀ t_pos, zero_mul]
  simp only [lovasz, layer_smul, Measure.integral_comp_div, abs_of_pos t_pos, smul_eq_mul]

theorem mean_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).mean = t * x.mean :=
  lovasz_smul val t x

theorem smul_le_smul_of_le (t : ℝ≥0) {x y : RealFiltration L} (h : x ≤ y) : t • x ≤ t • y := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [RealFiltration.zero_smul, RealFiltration.zero_smul]
  · refine le_def.2 fun a => ?_
    rw [step_smul ht, step_smul ht]
    exact le_def.1 h (a / t)

theorem smul_translate (t : ℝ≥0) (x : RealFiltration L) (c : ℝ) :
    t • x.translate c = (t • x).translate (t * c) := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [RealFiltration.zero_smul, translate_zero]
  · ext a
    simp only [step_smul ht, step_translate, sub_div,
      mul_div_cancel_left₀ c (NNReal.coe_ne_zero.2 ht)]

theorem smul_const (t : ℝ≥0) (c : ℝ) : t • (const c : RealFiltration L) = const (t * c) := by
  rw [const, smul_translate, RealFiltration.smul_zero, const]

theorem step_smul_indicator (t : ℝ≥0) (S : L) (a : ℝ) :
    (t • indicator S).step a = if a ≤ 0 then ⊤ else if a ≤ t then S else ⊥ := by
  obtain rfl | ht := eq_zero_or_pos t
  · simp +contextual [RealFiltration.zero_smul, step_zero]
  · simp [step_smul ht.ne', step_indicator, div_le_iff₀ (NNReal.coe_pos.2 ht)]

variable {x y : RealFiltration L} {R : ℝ} {𝒟 : Set L}

abbrev IsBounded (x : RealFiltration L) (R : ℝ) : Prop := IsInterleaved x 0 R

theorem IsBounded.top (h : x.IsBounded R) : ∀ a ≤ -R, x.step a = ⊤ := const_le_iff.1 h.1

theorem IsBounded.bot (h : x.IsBounded R) : ∀ a > R, x.step a = ⊥ := le_const_iff.1 h.2

theorem IsBounded.smul (h : x.IsBounded R) (t : ℝ≥0) : (t • x).IsBounded (t * R) := by
  rw [IsBounded, IsInterleaved, ← mul_neg, ← const, ← const, ← smul_const, ← smul_const]
  exact ⟨smul_le_smul_of_le t h.1, smul_le_smul_of_le t h.2⟩

def StepsIn (x : RealFiltration L) (𝒟 : Set L) : Prop := ∀ a, x.step a ∈ 𝒟

theorem stepsIn_zero (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) : (0 : RealFiltration L).StepsIn 𝒟 :=
  fun a => by grind [step_zero]

theorem StepsIn.translate (h : x.StepsIn 𝒟) (c : ℝ) : (x.translate c).StepsIn 𝒟 :=
  fun _ => h _

theorem StepsIn.smul (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (t : ℝ≥0) :
    (t • x).StepsIn 𝒟 := by
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [RealFiltration.zero_smul] using stepsIn_zero top bot
  · exact fun a => step_smul ht x a ▸ h (a / t)

def IsFinite (x : RealFiltration L) : Prop := (range x.step).Finite

theorem StepsIn.isFinite (h : x.StepsIn 𝒟) (finite : 𝒟.Finite) : x.IsFinite :=
  finite.subset (range_subset_iff.2 h)

theorem IsFinite.exists_stepsIn (h : x.IsFinite) :
    ∃ 𝒟 : Set L, 𝒟.Finite ∧ ⊤ ∈ 𝒟 ∧ ⊥ ∈ 𝒟 ∧ x.StepsIn 𝒟 :=
  ⟨insert ⊤ (insert ⊥ (range x.step)), (h.insert ⊥).insert ⊤, by simp, by simp, by simp [StepsIn]⟩

theorem IsFinite.smul (h : x.IsFinite) (t : ℝ≥0) : (t • x).IsFinite :=
  let ⟨_, finite, top, bot, steps⟩ := h.exists_stepsIn
  (steps.smul top bot t).isFinite finite

theorem IsFinite.translate (h : x.IsFinite) (c : ℝ) : (x.translate c).IsFinite :=
  (StepsIn.translate mem_range_self c).isFinite h

theorem IsFinite.sup_and_inf (hx : x.IsFinite) (hy : y.IsFinite) :
    (x ⊔ y).IsFinite ∧ (x ⊓ y).IsFinite :=
  have steps (f : L → L → L) (a) :=
    mem_image2_of_mem (f := f) (mem_range_self (f := x.step) a) (mem_range_self (f := y.step) a)
  ⟨StepsIn.isFinite (steps _) (.image2 _ hx hy), StepsIn.isFinite (steps _) (.image2 _ hx hy)⟩

theorem isFinite_zero : (0 : RealFiltration L).IsFinite :=
  (stepsIn_zero (by simp) (by simp)).isFinite (toFinite {⊤, ⊥})

noncomputable def truncate (x : RealFiltration L) (R : ℝ≥0) : RealFiltration L :=
  x ⊓ const R ⊔ const (-R)

theorem step_truncate (x : RealFiltration L) (R : ℝ≥0) (a : ℝ) :
    (x.truncate R).step a = if a ≤ -R then ⊤ else if a ≤ R then x.step a else ⊥ := by
  simp only [truncate, step_sup, step_inf, step_const]
  split_ifs <;> simp

theorem isBounded_truncate (x : RealFiltration L) (R : ℝ≥0) : (x.truncate R).IsBounded R :=
  ⟨le_sup_right, sup_le inf_le_right (translate_le_translate le_rfl (neg_le_self R.2))⟩

theorem StepsIn.truncate (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (R : ℝ≥0) :
    (x.truncate R).StepsIn 𝒟 := by
  intro a
  rw [step_truncate]
  split_ifs
  exacts [top, h a, bot]

end RealFiltration
