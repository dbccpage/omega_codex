import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.PrimeMultiples
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.TranslationLengths
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.PrimeParts

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Surf
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter Topology Real
open Integers (placesOver log_prime_pos)

variable {Z : Flow} [Finite Z.ker] {L : Lin} [World L] [Sheaves L] [Places L] {p : Nat.Primes} {v : L.Place} {a d h lo hi ξ Δ : ℝ} {σ : Z.ker}

theorem mass_band_singleton (a0 : 0 ≤ a) : mass (fullPeriodProfile p a ξ {σ}) = a / Nat.card Z.ker := by
  have := log_prime_pos p
  rw [fullPeriodProfile, mass_strip (by positivity) (by linarith), add_sub_cancel_left, div_mul_cancel₀ _ this.ne']

theorem mass_band_singleton_le (a0 : 0 ≤ a) : mass (fullPeriodProfile p a ξ {σ}) ≤ a := (mass_band_singleton a0).trans_le (div_le_self a0 (Nat.one_le_cast.2 Nat.card_pos))

section
variable {D : PrimeDivisors L Nat.Primes} {C : FullCurve D Z}

abbrev per (C : FullCurve D Z) (p : Nat.Primes) (a ξ : ℝ) (σ : Z.ker) : L.Sub Unit := C.K 1 (fullPeriodProfile p a ξ {σ})

theorem rk_per (m : a ∈ Ico 0 1) : rk (per C p a ξ σ) = 1 - a / Nat.card Z.ker := by
  rw [rk_K (isOpenProfile_band₂ m.1) ((mass_band_singleton_le m.1).trans_lt m.2), mass_band_singleton m.1]

namespace At
variable (k : At C p v) (one : colour (C.frob (p, v)) = 1)
include k one

theorem val_per (m : a ∈ Ico 0 1) (ξ ξ') : val v (per C p a ξ σ) = val v (per C p a ξ' σ) := by
  wlog l : ξ ≤ ξ'
  · exact (this k one m _ _ (le_of_not_ge l)).symm
  have P := log_prime_pos p
  have h0 := div_nonneg m.1 P.le
  refine of_pieces (Q := fun x y => val v (per C p a x σ) = val v (per C p a y σ)) P l (fun x y _ l _ s => ?_) fun _ _ _ _ _ => Eq.trans
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))) (by rw [Spec.rk_eq, Spec.rk_eq, rk_per m, rk_per m])
  have small := (mass_band_singleton_le (p := p) (ξ := x) (σ := σ) m.1).trans_lt m.2
  have sub {b c} (i : x ≤ b) (j : c ≤ x + log p) : bar (a / log p) b c {σ} ≤ fullPeriodProfile p a x {σ} := bar_mono h0 le_rfl i j subset_rfl
  have le {b c} (i : x ≤ b) (j : c ≤ x + log p) := C.K_anti (w := 1) (isOpen_bar h0) (isOpenProfile_band₂ m.1) (by simpa) (sub i j)
  have e := k.sharp.period (w := 1) 1 (isOpen_bar (a := x) (b := y) (U := {σ}) h0)
    ((mass_mono (isOpen_bar h0).profile (isOpenProfile_band₂ m.1).profile (sub le_rfl (by linarith))).trans_lt (by simpa))
  rw [zpow_one, shift_bar, one, mul_one, C.pos_frob] at e
  rw [← ex_zero]
  refine (k.ex_split (x := x + log p) h0 (by linarith) (by linarith) le_rfl (by rw [div_mul_cancel₀ _ P.ne']; exact m.2)).trans ?_
  rw [ex_of_le (le l le_rfl), ex_zero, e, ← ex_zero, ex_of_le (le le_rfl (by linarith)), add_zero]

theorem ex_colours {h' lo' hi' : ℝ} {U V : Set Z.ker} (h0 : 0 ≤ h) (h0' : 0 ≤ h') (dis : Disjoint U V)
    (m : mass (bar h lo hi U) + mass (bar h' lo' hi' V) < 1) (d) :
    ex v d (C.K 1 (bar h lo hi U)) (C.K 1 (bar h' lo' hi' V)) = mass (bar h' lo' hi' V) :=
  k.ex_apart (isOpen_bar h0) (isOpen_bar h0') m
    (fun n z q => by_contra fun ne => dis.notMem_of_mem_left (mem_bar q.ne').2 (by simpa [one] using (mem_bar ne).2)) d

theorem tendsto_per (h0 : 0 ≤ h) (l : lo ≤ hi) (s : hi ≤ lo + log p) (m : h * log p < a) (a1 : a < 1)
    (le : d ≤ (a - h * log p) * exp lo * D.ord p v) : Tendsto (fun ξ => ex v d (per C p a ξ σ) (C.K 1 (bar h lo hi {σ}))) atTop (𝓝 0) := by
  have P := log_prime_pos p
  have a0 : 0 ≤ a := (mul_nonneg h0 P.le).trans m.le
  refine of_pieces (Q := fun x y => Tendsto (fun ξ => ex v d (per C p a ξ σ) (C.K 1 (bar h x y {σ}))) atTop (𝓝 0)) (δ := (1 - a) / 2)
    (by linarith) l (fun x y i j t n => ?_) fun x y i j n e f =>
      squeeze_zero (fun _ => ex_nonneg ..) (fun _ => k.ex_split h0 i j (n.trans s) (m.trans a1)) (by simpa using e.add f)
  have h2 : h < 2 := by nlinarith [half_lt_log p]
  have small : mass (bar h x y {σ}) < 1 - a := (mass_bar_le h0 j).trans_lt (by nlinarith)
  have lim := (k.near_K_band_power a0 a1).tendsto_ex (.const (C.K 1 (bar h x y {σ}))) d
  have := k.lies.pos; have := sub_pos.2 m
  rw [k.ex_power h0 j (by linarith) m a1.le (le.trans (by gcongr))] at lim
  refine squeeze_zero (fun _ => ex_nonneg ..) (fun ξ => ?_) lim
  have e : fullPeriodProfile p a ξ {σ}ᶜ + fullPeriodProfile p a ξ {σ} = fullPeriodProfile p a ξ univ := bar_compl
  have o U := isOpenProfile_band₂ (Z := Z) (p := p) (ξ := ξ) (U := U) a0
  have sum : mass (fullPeriodProfile p a ξ {σ}ᶜ) + mass (fullPeriodProfile p a ξ {σ}) = a := by rw [← mass_add (o _).profile (o _).profile, e, mass_whole a0]
  have lt : mass (fullPeriodProfile p a ξ {σ}ᶜ) + mass (bar h x y {σ}) < 1 := by linarith [mass_nonneg (o {σ}).profile]
  have x : ex v d (C.K 1 (fullPeriodProfile p a ξ {σ}ᶜ)) _ = _ := k.ex_colours one (div_nonneg a0 P.le) h0 disjoint_compl_left lt d
  rw [← k.ex_twist (o {σ}ᶜ) (o {σ}) (isOpen_bar h0) (by linarith), e,
    (C.K_add (w := 1) (o {σ}ᶜ) (isOpen_bar (U := {σ}) h0) (fun z i j => notMem_of_mem_compl (mem_bar i.ne').2 (mem_bar j.ne').2) (by rwa [Nat.cast_one])).1]
  refine (ex_inf_le ..).trans ?_
  rw [ex_of_le (C.K_anti (o _) (o univ) (by rwa [mass_whole a0, Nat.cast_one]) (e ▸ le_add_of_nonneg_right (o _).nonneg)), x, zero_add]
  exact add_le_of_nonpos_right (sub_nonpos.2 ((Values.exc_le_one_sub_rk _ le_rfl).trans (by rw [rk_K (isOpen_bar h0) (by linarith), sub_sub_cancel])))

end At
end

theorem ae_frequently_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ} (i : ∀ n, Integrable (f n) μ) (p : ∀ n, 0 ≤ᵐ[μ] f n)
    (t : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) : ∀ᵐ x ∂μ, ∀ ε > 0, ∃ᶠ n in atTop, f n x < ε := by
  have m : TendstoInMeasure μ f atTop 0 := tendstoInMeasure_iff_norm.2 fun ε ε0 => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ENNReal.tendsto_ofReal (t.div_const ε)) (fun _ => bot_le) fun n => ?_
    simp only [← integral_div]
    refine (measure_mono_ae ?_).trans (((i n).div_const ε).measure_le_integral ((p n).mono fun _ h => div_nonneg h ε0.le) (s := {x | 1 ≤ f n x / ε}) fun _ h => h)
    filter_upwards [p n] with x h (l : ε ≤ ‖_‖)
    exact (one_le_div ε0).2 (by simpa [abs_of_nonneg (show 0 ≤ f n x from h)] using l)
  obtain ⟨s, mono, lim⟩ := m.exists_seq_tendsto_ae
  exact lim.mono fun x h ε ε0 => mono.tendsto_atTop.frequently (h.eventually (gt_mem_nhds ε0)).frequently

variable [Integers.Large L] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z} {C : FullCurve Θ.primes Z} [C.Sharp]

variable (C p) in
structure IsSplitting (cell : L.Place → Z.ker) (c : Z.ker → ℝ → L.Sub Unit) : Prop where
  isPart (γ) : IsPart Θ.primes p {v | cell v = γ}
  neutral (γ) (a : ℝ) : Neutral (c γ a)
  anti (γ) : AntitoneOn (c γ) (Ico 0 1)
  rk_eq (γ) : ∀ a ∈ Ico 0 1, rk (c γ a) = 1 - a / Nat.card Z.ker
  vanish (γ σ : Z.ker) {a h lo hi Δ : ℝ} : 0 ≤ h → lo ≤ hi → hi ≤ lo + log p → a < 1 → 0 < Δ → Δ ≤ (a - h * log p) * exp lo →
    ∀ᵐ v ∂placesOver Θ.primes p, cell v = γ * σ → ReductionLE v (Δ * Θ.primes.ord p v) (c γ a) (C.K 1 (bar h lo hi {σ}))

omit [Integers.Large L] [C.Sharp] in
theorem IsSplitting.law [Gentle C] {cell c} (s : IsSplitting p C cell c) (γ) :
    (placesOver Θ.primes p).real {v | cell v = γ} = (Nat.card Z.ker : ℝ)⁻¹ := by
  have := Fintype.ofFinite Z.ker
  have P := log_prime_pos p
  refine (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun γ => (placesOver Θ.primes p).real {v | cell v = γ})
    (g := fun _ => (Nat.card Z.ker : ℝ)⁻¹) fun γ _ => ?_).1 ?_ γ (Finset.mem_univ _)
  · have le : (placesOver Θ.primes p).real {v | cell v = γ} ≤ 1 := measureReal_le_one
    have := rk_le_of_zeros (C := C) (d := (placesOver Θ.primes p).real {v | cell v = γ} / 2) (s.neutral γ (1 / 2)).1 (by linarith) fun ε ε0 => by
      filter_upwards [Ioc_mem_nhdsGT (one_half_pos (α := ℝ)), Ioo_mem_nhdsGT (div_pos (lt_min one_half_pos ε0) P)] with h ⟨h0, h1⟩ ⟨_, h2⟩
      rw [lt_div_iff₀ P, lt_min_iff] at h2
      refine .of_forall fun ξ => ?_
      have d := mul_pos (sub_pos.2 h2.1) (exp_pos ξ)
      refine (Vanishes.of_depths (D := Θ.primes) (s.neutral γ _).1 (bdl_K_bar_of_mass_lt_one C h0.le ((mass_bar_le h0.le (by linarith)).trans_lt (by nlinarith))) {p}
        (fun _ => {v | cell v = γ}.indicator fun _ => (1 / 2 - h * log p) * exp ξ) (fun _ _ => indicator_nonneg fun _ _ => d.le)
        (fun _ _ => (integrable_const _).indicator (s.isPart γ).1) fun q m => ?_).mono (subset_univ _) ?_
      · rw [Finset.mem_singleton.1 m]
        filter_upwards [s.vanish γ 1 (hi := ξ + h) h0.le (by linarith) (by linarith [half_lt_log p]) one_half_lt_one d le_rfl] with v k q
        have m := mem_of_indicator_ne_zero q.ne'
        rw [indicator_of_mem m]; exact k (by simpa using m)
      · rw [Finset.sum_singleton, integral_indicator_const _ (s.isPart γ).1, smul_eq_mul, ← mul_assoc]
        gcongr; nlinarith [h2.2, mul_pos h0 P]
    rw [s.rk_eq γ _ (by norm_num), div_eq_mul_inv] at this; linarith
  · refine (sum_measureReal_preimage_singleton .univ (f := cell) fun γ _ => (s.isPart γ).1).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]; simp

variable (b : C.BelongsTo N)
include b

omit [Integers.Large L] [C.Sharp] in
theorem act_per (m : a ∈ Ico 0 1) (u : Z) : N.act u (per C p a ξ σ) = per C p a (ξ + Z.pos u) (σ * colour u) :=
  (b.act_K (w := 1) (ψ := fullPeriodProfile p a ξ {σ}) u (isOpenProfile_band₂ m.1) (by simpa using (mass_band_singleton_le m.1).trans_lt m.2)).trans
    (congrArg _ ((shift_bar u σ).trans (by rw [fullPeriodProfile, add_right_comm ξ])))

variable (good : p ∈ C.good) (split : ∀ᵐ v ∂placesOver Θ.primes p, colour (C.frob (p, v)) = 1)
include good split

open Maass.Legs in
theorem exists_values : ∃ c : Z.ker → ℝ → L.Sub Unit, (∀ γ a, Neutral (c γ a)) ∧
    ∀ᵐ v ∂placesOver Θ.primes p, ∃ δ, ∀ a ∈ Ico 0 1, ∀ γ, val v (c γ a) = val v (per C p a 0 (γ⁻¹ * δ)) := by
  have fine : ∀ᵐ v ∂placesOver Θ.primes p, Z.HasLength (CoverPoint.place N v).periods (log p) ∧ (CoverPoint.place N v).Unramified := by
    filter_upwards [b.periods p good] with v e
    rw [CoverPoint.Unramified, show (CoverPoint.place N v).periods = _ from SetLike.coe_injective e]
    have P := log_prime_pos p
    refine ⟨by simpa only [C.pos_frob] using Flow.hasLength_zpowers (u := C.frob (p, v)) (by rwa [C.pos_frob]), ?_⟩
    rintro _ ⟨n, rfl⟩ z
    simp only [Flow.pos_zpow, C.pos_frob, mul_eq_zero, P.ne', or_false, Int.cast_eq_zero] at z
    simp [z]
  obtain ⟨w, ⟨l, u⟩, k, one⟩ := (fine.and ((ae_at good).and split)).exists
  choose c n e using fun (γ : Z.ker) a => ConstantOrbits.const (.place N w) l u (b.mem_K 1 (fullPeriodProfile p a 0 {γ⁻¹}))
  refine ⟨c, n, fine.mono fun v f => ?_⟩
  obtain ⟨g, h⟩ := ConstantOrbits.meet (.place N w) (.place N v) l u f.1
  refine ⟨(colour g)⁻¹, fun a m γ => ?_⟩
  obtain ⟨X, x, i, j⟩ := h _ (per C p a 0 (γ⁻¹ * (colour g)⁻¹)) (b.mem_K ..)
  rw [act_per b m, inv_mul_cancel_right] at i
  have same : val w (c γ a) = val w X := (e γ a).symm.trans ((k.val_per one m ..).trans i)
  have r := congrArg rk (val_inf w (n γ a) x)
  rw [Spec.rk_eq] at r
  have h₁ := eq_of_le_of_rk_le (inf_le_left (a := c γ a) (b := X)) (by rw [r, ← same, inf_idem, Spec.rk_eq])
  have h₂ := eq_of_le_of_rk_le (inf_le_right (a := c γ a) (b := X)) (by rw [r, same, inf_idem, Spec.rk_eq])
  rw [← h₁, h₂]; exact j.symm

variable (spread : GaloisCurveConstruction.Spread Θ Θ.primes)
include spread

theorem ae_vanish {X : L.Sub Unit} (x : Neutral X) (h0 : 0 ≤ h) (l : lo ≤ hi) (s : hi ≤ lo + log p) (a1 : a < 1) (d0 : 0 < Δ)
    (le : Δ ≤ (a - h * log p) * exp lo) :
    ∀ᵐ v ∂placesOver Θ.primes p, val v X = val v (per C p a 0 σ) → ReductionLE v (Δ * Θ.primes.ord p v) X (C.K 1 (bar h lo hi {σ})) := by
  have lt : h * log p < a := sub_pos.1 (pos_of_mul_pos_left (d0.trans_le le) (exp_pos _).le)
  have m : a ∈ Ico 0 1 := ⟨(mul_nonneg h0 (log_prime_pos p).le).trans lt.le, a1⟩
  have ac : placesOver Θ.primes p ≪ volume := withDensity_absolutelyContinuous ..
  obtain ⟨J, eJ⟩ : ∃ J, J = Δ • Θ.primes.ord p := ⟨_, rfl⟩
  have iJ : Integrable J := eJ ▸ (integrable_order _).smul Δ
  have J0 v : 0 ≤ J v := eJ ▸ mul_nonneg d0.le (order_nonneg ..)
  set Y := per C p a 0 σ
  have bd (c : ℝ) v : ‖J v * excessAtDepth X Y v (c * J v)‖ ≤ J v := by
    rw [norm_of_nonneg (mul_nonneg (J0 v) (excAt_nonneg ..))]
    exact mul_le_of_le_one_right (J0 v) ((excessAt_le_excess ..).trans ((excess_le_rk₂ ..).trans (rk_le_one X)))
  have mJ : Measurable J := eJ ▸ (measurable_order _).const_smul Δ
  have ig (c : ℝ) : Integrable fun v => J v * excessAtDepth X Y v (c * J v) := iJ.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall (bd c))
  have i0 : Integrable fun v => J v * excessAtDepth X Y v 0 := by simpa using ig 0
  have eq : ∀ᵐ v ∂placesOver Θ.primes p, 0 < J v ∧ RegularPlace v ∧ ∀ ξ, excessUpToDepth X (per C p a ξ σ) v (J v) - J v * excessAtDepth X Y v 0 =
      J v * (ex v (J v) X (per C p a ξ σ) - ex v 0 X (per C p a ξ σ)) := by
    filter_upwards [ae_at good, split, ac.ae_le (ae_excAt_zero X Y)] with v k one e
    have q : 0 < J v := eJ ▸ mul_pos d0 k.lies.pos
    exact ⟨q, k.lies.regular, fun ξ => by rw [e, excTo_eq_ex k.lies.regular q, ex_zero, k.val_per one m ξ 0, mul_sub]⟩
  have pos (n : ℕ) : 0 ≤ᵐ[volume] fun v => excessUpToDepth X (per C p a n σ) v (J v) - J v * excessAtDepth X Y v 0 := by
    filter_upwards [Values.ae_placesOver.1 eq] with v h
    obtain z | q := (order_nonneg (Θ.primes.div p) v).eq_or_lt
    · simp [eJ, ← z]
    · exact (h q).2.2 n ▸ mul_nonneg (J0 v) (sub_nonneg.2 (ex_mono (h q).2.1 (J0 v) ..))
  have lim : Tendsto (fun n : ℕ => ∫ v, J v * excessAtDepth X Y v (exp (-n) * J v)) atTop (𝓝 (∫ v, J v * excessAtDepth X Y v 0)) :=
    tendsto_integral_of_dominated_convergence J (fun _ => (ig _).1) iJ (fun _ => .of_forall (bd _)) <| .of_forall fun v =>
      ((continuousWithinAt_excessAtDepth X Y v 0).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨by simpa using (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const (J v),
          .of_forall fun _ => mul_nonneg (exp_pos _).le (J0 v)⟩)).const_mul _
  have often := ae_frequently_lt (fun n : ℕ => (integrable_excessUpToDepth X (per C p a n σ) iJ).sub' i0) pos <| by
    refine squeeze_zero (fun n => integral_nonneg_of_ae (pos n)) (fun n => ?_) (tendsto_sub_nhds_zero_iff.2 lim)
    have e := excMod_act N spread p (B := Y) (N.act.constants_le x) (b.mem_K ..) x.1
      (bdl_K_bar_of_mass_lt_one C (div_nonneg m.1 (log_prime_pos p).le) ((mass_band_singleton_le m.1).trans_lt a1)) (mul_pos (exp_pos (-n)) d0) (Z.real n)
    rw [N.act.const _ x, act_per b m, Flow.exp, Z.pos_real, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, mul_smul, ← eJ,
      colour_real, mul_one, zero_add, excMod, excMod, ← integral_const_mul] at e
    rw [integral_sub (integrable_excessUpToDepth _ _ iJ) i0, e, sub_le_sub_iff_right]
    refine integral_mono ((integrable_excessUpToDepth _ _ (iJ.smul _)).const_mul _) (ig _) fun v => ?_
    refine (mul_le_mul_of_nonneg_left (excessUpToDepth_le_mul X Y v (mul_nonneg (exp_pos _).le (J0 v))) (exp_pos _).le).trans_eq ?_
    simp [← mul_assoc, ← exp_add]
  filter_upwards [ae_at good, split, eq, ac.ae_le often] with v k one ⟨q, r, e⟩ f same
  have eJ' : Δ * Θ.primes.ord p v = J v := by rw [eJ]; rfl
  rw [eJ', r.reductionLE_iff_redAt_le q, ← excess_eq_zero₂, ← ex_pos q]
  refine le_antisymm (le_of_forall_pos_le_add fun ε ε0 => ?_) (ex_nonneg ..)
  have t := (k.tendsto_per one (σ := σ) (d := J v) h0 l s lt a1 (eJ' ▸ mul_le_mul_of_nonneg_right le k.lies.pos.le)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, i, j⟩ := ((f _ (mul_pos q (half_pos ε0))).and_eventually (t.eventually (gt_mem_nhds (half_pos ε0)))).exists
  rw [e, ex_zero, same, k.val_per one m n 0, excess_self₃, sub_zero] at i
  linarith [lt_of_mul_lt_mul_left i q.le, ex_triangle v (J v) X (per C p a n σ) (C.K 1 (bar h lo hi {σ})), Function.comp_apply.symm.trans_lt j]

theorem exists_isSplitting [GaloisCurveConstruction.Saturated L] : ∃ cell c, IsSplitting p C cell c := by
  obtain ⟨c, n, values⟩ := exists_values b good split
  have quarter : (1 / 4 : ℝ) ∈ Ico 0 1 := by norm_num
  have P := log_prime_pos p
  let cell v : Z.ker := Classical.epsilon fun γ => dist (val v (c γ (1 / 4))) (val v (per C p (1 / 4) 0 1)) = 0
  have meas : Measurable[GaloisCurveConstruction.parts Θ.primes p] cell := (measurable_of_finite (Classical.epsilon (α := Z.ker))).comp
    (@Measurable.of_eval _ _ _ (GaloisCurveConstruction.parts Θ.primes p) _ _ fun γ => (measurable_id.eq_const (0 : ℝ)).comp (GaloisCurveConstruction.parts_dist Θ.primes p _ _))
  replace values : ∀ᵐ v ∂placesOver Θ.primes p, ∀ a ∈ Ico 0 1, ∀ γ, val v (c γ a) = val v (per C p a 0 (γ⁻¹ * cell v)) := by
    filter_upwards [values, ae_at good, split] with v ⟨δ, e⟩ k one
    suffices cell v = δ by rwa [this]
    have : dist (val v (c (cell v) (1 / 4))) _ = 0 := Classical.epsilon_spec (p := fun γ => dist (val v (c γ (1 / 4))) (val v (per C p (1 / 4) 0 1)) = 0)
      ⟨δ, by simp only [e _ quarter, inv_mul_cancel, dist_self]⟩
    rw [dist_eq_zero, e _ quarter] at this
    by_contra ne
    have x : ex v 0 (per C p (1 / 4) 0 ((cell v)⁻¹ * δ)) (per C p (1 / 4) 0 1) = mass (fullPeriodProfile p (1 / 4) 0 {1}) :=
      k.ex_colours one (by positivity) (by positivity) (disjoint_singleton.2 (mt inv_mul_eq_one.1 ne))
        ((add_le_add (mass_band_singleton_le quarter.1) (mass_band_singleton_le quarter.1)).trans_lt (by norm_num)) 0
    rw [ex_zero, this, excess_self₃, mass_band_singleton quarter.1] at x
    exact (div_pos (by norm_num) (Nat.cast_pos.2 Nat.card_pos)).ne x
  obtain ⟨w, e⟩ := values.exists
  refine ⟨cell, c, fun γ => ⟨(meas (.singleton γ)).1, GaloisCurveConstruction.Saturated.out (meas (.singleton γ)).2⟩, n, fun γ a m a' m' l => ?_, fun γ a m => ?_,
    fun γ σ a h lo hi Δ h0 l s a1 d0 le => ?_⟩
  · refine inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left ?_)
    rw [← (val w).rk_eq (_ ⊓ _), val_inf w (n ..) (n ..), inf_eq_left.2, Spec.rk_eq]
    rw [e a m, e a' m']
    exact (val w).mono (C.K_anti (isOpenProfile_band₂ m.1) (isOpenProfile_band₂ m'.1) (by simpa using (mass_band_singleton_le m'.1).trans_lt m'.2)
      (bar_mono (div_nonneg m'.1 P.le) (by gcongr) le_rfl le_rfl subset_rfl))
  · rw [← (val w).rk_eq, e a m, Spec.rk_eq, rk_per m]
  · have lt : h * log p < a := sub_pos.1 (pos_of_mul_pos_left (d0.trans_le le) (exp_pos _).le)
    filter_upwards [values, ae_vanish b good split spread (σ := σ) (n γ a) h0 l s a1 d0 le] with v e k i
    exact k (by rw [e a ⟨(mul_nonneg h0 P.le).trans lt.le, a1⟩, i, inv_mul_cancel_left])

end FiniteCoverTheory.DivisibilityMarkings.Surf
