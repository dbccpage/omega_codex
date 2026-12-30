import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.Multiples
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Surface
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees Filter Topology MeasureTheory Sec
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [inst : Terms W K] {Q : Surface K}
  {S : Finset ℕ} {p p' : ℕ} {c s t a a' b : ℝ} {B : Strip G} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit}
  {v : ℕ × G} {y z : GaussianFoundations.Flag (W.Sub Unit)} {η : ℝ}

open Classical in
variable (K) in
def single {α : Type*} [Zero α] (v : ℕ × G) (x : α) (w : ℕ × G) : α := if w.1 = v.1 ∧ (K.Split v.1 → w.2 = v.2) then x else 0

open Classical in
variable (K) in
def weight (v : ℕ × G) : ℝ := if K.Split v.1 then (Fintype.card G : ℝ)⁻¹ else 1

theorem weight_pos (v : ℕ × G) : 0 < weight K v := by unfold weight; positivity

theorem weight_le (v : ℕ × G) : weight K v ≤ 1 := by unfold weight; split_ifs; exacts [Nat.cast_inv_le_one _, le_rfl]

theorem mass_single (v : ℕ × G) (x : ℝ) : mass (single K v x) = weight K v * x := by
  rw [mass_eq_sum (A := {v.1}) fun w n => by simp_all [single]]
  by_cases h : K.Split v.1
  · rw [Finset.sum_singleton, Fintype.sum_eq_single v.2 fun γ n => by simp [single, h, n]]
    simp [single, weight, h, div_eq_inv_mul]
  · simp [single, weight, h]

theorem apply_single {α β : Type*} [Zero α] [Zero β] (f : α → β) (v : ℕ × G) (x : α) (w) (z : f 0 = 0 := by simp) :
    f (single K v x w) = single K v (f x) w := by unfold single; split_ifs; exacts [rfl, z]

variable (K) in
def plus (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (v : ℕ × G) (y : GaussianFoundations.Flag (W.Sub Unit)) (w : ℕ × G) : GaussianFoundations.Flag (W.Sub Unit) := (C w + single K v y w)

theorem markedAt_plus (k : MarkedAt K.Split Q.Good S C) (g : Q.Good v.1) (y : GaussianFoundations.Flag (W.Sub Unit)) :
    MarkedAt K.Split Q.Good (insert v.1 S) (plus K C v y) := by
  have good : ∀ q ∈ insert v.1 S, Q.Good q := Finset.forall_mem_insert .. |>.2 ⟨g, k.good⟩
  refine (k.mono (Finset.subset_insert ..) good).map₂ ⟨good, fun w n => by simp_all [single], fun q γ γ' n => ?_⟩ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)
  by_cases e : q = v.1 <;> simp_all [single]

theorem neutral_plus (n : ∀ v, Neutral (C v)) (ny : Neutral y) (w) : Neutral (plus K C v y w) :=
  neutral_flag_add (n w) (by unfold single; split_ifs; exacts [ny, neutral_zero])

theorem mean_av_plus (k : MarkedAt K.Split Q.Good S C) (g : Q.Good v.1) (y : GaussianFoundations.Flag (W.Sub Unit)) :
    GaussianFoundations.Flag.mean (av (plus K C v y)) = GaussianFoundations.Flag.mean (av C) + weight K v * GaussianFoundations.Flag.mean y := by
  have m := (markedAt_plus k g y).isMarking
  rw [← sub_eq_iff_eq_add', mean_av m, mean_av k.isMarking, ← mass_sub (m.map GaussianFoundations.Flag.mean).toSupp (k.isMarking.map GaussianFoundations.Flag.mean).toSupp, ← mass_single]
  exact congrArg _ (funext fun w => by rw [plus, GaussianFoundations.Flag.mean_add, add_sub_cancel_left, apply_single GaussianFoundations.Flag.mean])

theorem energy_plus (k : MarkedAt K.Split Q.Good S C) (n : ∀ v, Neutral (C v)) (g : Q.Good v.1) (out : v.1 ∉ S) (ny : Neutral y)
    (hs : 0 < s) (σ : G) : ‖av (plus K C v y)‖ ^ 2 - ‖av C‖ ^ 2 -
      2 * weight K v * (J (v.1, v.2 * σ) (translateAverage C s σ) ((s : ℝ) • y) / s) ∈ Set.Icc 0 ((weight K v * ‖y‖) ^ 2) := by
  have m := markedAt_plus k g y
  have := norm_av_sq_sub_mem_Icc (k.isMarking.turn s σ) (m.isMarking.turn s σ)
  have d : (mass fun w => dist (turn C s σ w) (turn (plus K C v y) s σ w)) = s * (weight K v * ‖y‖) := by
    simp only [turn, dist_dil_all, max_eq_left hs.le, mass_const_mul, plus, dist_comm (C _), dist_add_left_eq_norm]
    rw [← mass_single, ← mass_colour (single K v (‖y‖)) σ⁻¹]
    exact congrArg (s * mass ·) (funext fun w => apply_single (@norm (GaussianFoundations.Flag _) _) ..)
  have l (x) : loc (turn (plus K C v y) s σ) x - loc (turn C s σ) x = weight K v * J (v.1, v.2 * σ) x ((s : ℝ) • y) := by
    rw [loc, loc, ← mass_sub ((m.isMarking.turn s σ).supp_J x) ((k.isMarking.turn s σ).supp_J x), ← mass_single,
      ← mass_colour (single K v _) σ⁻¹]
    refine congrArg _ (funext fun ⟨q, γ⟩ => ?_)
    simp only [turn, plus, single]
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      rw [k.zero (v.1, γ * σ⁻¹) out, FiniteCoverTheory.Flags.flag_zero_add, GaussianFoundations.Flag.smul_zero, J_zero, sub_zero]
      by_cases split : K.Split v.1
      · rw [← h split, inv_mul_cancel_right]
      · exact J_eq_of_not_split _ _ _ _ split
    · simp
  rw [d, l] at this
  simp only [← dil_translateAverage _ hs, GaussianFoundations.Flag.norm_smul _ hs.le, J_dil _ _ _ hs.le, norm_translateAverage σ k n hs, norm_translateAverage σ m (neutral_plus n ny) hs] at this
  rw [← mul_div_cancel₀ (J _ _ _) hs.ne'] at this
  constructor <;> refine le_of_mul_le_mul_left ?_ (pow_pos hs 2) <;> linarith [this.1, this.2]

private theorem pair_le (k : MarkedAt K.Split Q.Good S C) (n : ∀ v, Neutral (C v)) (nz : Neutral z) (hs : 0 < s) (ht : 0 < t) (σ τ : G) :
    GaussianFoundations.Flag.pair (translateAverage C s σ) z ≤ GaussianFoundations.Flag.pair (translateAverage C t τ) z + ‖z‖ ^ 2 := by
  have fin : height (translateAverage C t τ) ≠ ∞ := height_dil_ne_top (heightAverageNeTop (k.isMarking.turn t τ)) (inv_pos.2 ht).le
  by_contra! lt
  obtain ⟨N, big⟩ := exists_lt_nsmul (mul_pos ht (sub_pos.2 lt)) (height (translateAverage C t τ)).toReal
  obtain ⟨P, good, rfl⟩ := Set.Infinite.exists_subset_card_eq (s := {q | Q.Good q ∧ q ∉ S}) (fun h => by
    obtain ⟨q, a, b⟩ := Q.exists_good (h.toFinset ∪ S)
    simp_all) N
  have m := isMarking_over (G := G) K.Split P fun _ => t
  have up := deg_le (m.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul · z)) fin
  rw [av_smul_of_neutral m (fun _ => by positivity) nz, mass_over _ fun _ => t, GaussianFoundations.Flag.pair_smul_right _ _ (by positivity), deg, loc] at up
  have low := mass_le_mass (isMarking_over K.Split P fun _ => t * (GaussianFoundations.Flag.pair (translateAverage C s σ) z - ‖z‖ ^ 2)).toSupp
    ((m.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul · z)).supp_J (translateAverage C t τ)) fun ⟨q, γ⟩ => by
      dsimp only
      split_ifs with h
      swap; · simp
      have x := (energy_plus (v := (q, γ * τ⁻¹)) k n (good h).1 (good h).2 nz hs σ).1
      have y := (energy_plus (v := (q, γ * τ⁻¹)) k n (good h).1 (good h).2 nz ht τ).2
      have w := weight_pos (K := K) (q, γ * τ⁻¹)
      have j := pair_le_J (q, γ * τ⁻¹ * σ) (translateAverage C s σ) ((s : ℝ) • z)
      rw [GaussianFoundations.Flag.pair_smul_right _ _ hs.le, ← le_div_iff₀' hs] at j
      simp only [inv_mul_cancel_right] at x y
      refine (le_div_iff₀' ht).1 (le_of_mul_le_mul_left ?_ w)
      have p := mul_nonneg w.le (sq_nonneg (‖z‖))
      linarith [mul_le_mul_of_nonneg_left j w.le, mul_le_of_le_one_right p (weight_le (K := K) (q, γ * τ⁻¹))]
  rw [mass_over _ fun _ => t * (GaussianFoundations.Flag.pair (translateAverage C s σ) z - ‖z‖ ^ 2)] at low
  simp only [Finset.sum_const, nsmul_eq_mul] at up low big
  linarith

theorem pair_translateAverage (σ : G) (k : MarkedAt K.Split Q.Good S C) (n : ∀ v, Neutral (C v)) (hs : 0 < s) (nz : Neutral z) :
    GaussianFoundations.Flag.pair (translateAverage C s σ) z = GaussianFoundations.Flag.pair (av C) z := by
  have {s t} (hs : 0 < s) (ht : 0 < t) (σ τ : G) : GaussianFoundations.Flag.pair (translateAverage C s σ) z ≤ GaussianFoundations.Flag.pair (translateAverage C t τ) z := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt e (‖z‖ ^ 2)
    have := pair_le k n (neutral_dil d.le nz) hs ht σ τ
    simp only [GaussianFoundations.Flag.pair_smul_right _ _ d.le, GaussianFoundations.Flag.norm_smul _ d.le] at this
    exact le_of_mul_le_mul_left (by linarith [mul_lt_mul_of_pos_left lt d]) d
  exact translateAverage_one C ▸ (this hs one_pos σ 1).antisymm (this one_pos hs 1 σ)

variable (Q) in
def widths (S : Finset ℕ) (p : ℕ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : GaussianFoundations.Flag (W.Sub Unit) := GaussianFoundations.Flag.ind (Q.sections S C) ⊓ GaussianFoundations.Flag.map (Q.ord p) left

theorem inCap_widths (g : Q.Good p) : Q.widths S p C ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1) := 
  ⟨le_inf (inCap_indic _).1 (inCap_map _ (Q.inCap_ord g)).1, inf_le_left.trans (inCap_indic _).2⟩

theorem step_widths (g : Q.Good p) (pos : 0 < t) : (Q.widths S p C) t = Q.sections S C ⊓ Q.horizontalVanishing p t := by
  rw [widths, GaussianFoundations.Flag.inf_apply, map_apply_of_isSpec embL.toIsSpec, ← horizontalVanishing]
  obtain h | h := le_total t 1
  · rw [step_indic_of_mem _ pos h]
  · rw [horizontalVanishing_of_one_le g h, inf_bot_eq, inf_bot_eq]

theorem len_widths (k : Q.Small S C) (g : Q.Good p) (out : p ∉ S) : 2 * GaussianFoundations.Flag.mean (Q.widths S p C) = ‖av C‖ ^ 2 + 2 * GaussianFoundations.Flag.mean (av C) + 1 := by
  obtain ⟨p', c, f⟩ := exists_frame_of k.good g out
  have e := size_sq_eq ((anchor_nonneg (by norm_num)).trans (FiniteCoverTheory.Flags.InCap.shift k.av_mem_Icc_neg_quarter_zero (s := 1)).1)
  rw [GaussianFoundations.Flag.norm_shift_sq, rate_one, ← integral_indicator measurableSet_Ioi] at e
  have l : GaussianFoundations.Flag.excess (Q.widths S p C) (GaussianFoundations.Flag.const 0) 0 = ∫ t, (Set.Ioi 0).indicator (surplus (GaussianFoundations.Flag.shift (av C) 1)) t := by
    refine (gap_eq_integral ..).trans (congrArg _ (funext fun t => ?_))
    obtain h | h := le_or_gt t 0
    · simp [GaussianFoundations.Flag.zero_apply, h, FiniteCoverTheory.Flags.exc_eq_zero_of_le]
    have := f.len_sections k isCurve_top h.le le_rfl
    rw [zeros_top, horizontalVanishing_of_nonpos f.snd le_rfl, inf_top_eq] at this
    simp [GaussianFoundations.Flag.zero_apply, h, h.not_ge, step_widths g h, GaussianFoundations.excess_of_ge₂, gap_of_ge, this, rank, surplus, call_shift_right]
  rw [gap_of_ge (inCap_widths g).1, GaussianFoundations.Flag.mean_const] at l
  linarith

theorem sections_plus (k : MarkedAt K.Split Q.Good S C) (g : Q.Good v.1) (out : v.1 ∉ S) (y : GaussianFoundations.Flag (W.Sub Unit)) :
    Q.sections (insert v.1 S) (plus K C v y) = Q.obey v y ⊓ Q.sections S C := by
  rw [sections, Finset.inf_insert]
  refine congrArg₂ _ (le_antisymm ((Finset.inf_le (Finset.mem_univ v.2)).trans_eq ?_) (Finset.le_inf fun γ _ => ?_))
    (Finset.inf_congr rfl fun q m => by simp [plus, single, ne_of_mem_of_not_mem m out])
  · simp [plus, single, k.zero v out]
  rw [plus, k.zero (v.1, γ) out, FiniteCoverTheory.Flags.flag_zero_add, single]
  split_ifs with h
  · by_cases split : K.Split v.1
    · rw [show γ = v.2 from h.2 split]
    · rw [obey, obey, Q.curve_eq_ord_of_not_split split, Q.curve_eq_ord_of_not_split (v := (v.1, γ)) split]
  · have := left_le_step (b := 0) (m := 0) (by simp) (Q.curve (v.1, γ)) 0
    rw [step_eq_top (Q.inCap_curve (v := (v.1, γ)) g) le_rfl, GaussianFoundations.Flag.Map.top, add_zero] at this
    exact le_top.trans this

theorem size_le_of_inCap (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-a)) (GaussianFoundations.Flag.const a)) (pos : 0 ≤ a) : ‖y‖ ≤ a := by
  simpa [dist_origin] using Shtuka₂.Average.dist_le_of_shift (y := y) (z := 0) pos (h.2.trans_eq (const_eq_shift a)) (le_shift_iff.2 ((shift_origin (-a)).trans_le h.1))

variable (Q) in
structure Smaller (S : Finset ℕ) (b : ℝ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : Prop extends MarkedAt K.Split Q.Good S C where
  neutral (v : ℕ × G) : Neutral (C v)
  nonneg : 0 ≤ b
  le : (S.card + 1) * b ≤ 1 / 4
  inCap (v : ℕ × G) : C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const 0)

theorem Smaller.small (k : Q.Smaller S b C) : Q.Small S C := ⟨k.toMarkedAt, k.neutral, b, k.nonneg, by linarith [k.le, k.nonneg], k.inCap⟩

theorem Smaller.gap_obey (k : Q.Smaller S b C) (f : Q.Frame S p v.1 c) (ny : Neutral y) (cap : y ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const 0)) :
    2 * GaussianFoundations.Flag.excess (Q.widths S p C) (GaussianFoundations.Flag.ind (Q.obey v y)) 0 = ‖av C‖ ^ 2 - ‖av (plus K C v y)‖ ^ 2 - 2 * weight K v * GaussianFoundations.Flag.mean y := by
  have m : Q.Small (insert v.1 S) (plus K C v y) := ⟨markedAt_plus k.toMarkedAt f.snd y, neutral_plus k.neutral ny, b, k.nonneg,
    by simpa [f.snd_notMem] using k.le, fun w => by
      rw [plus, single]
      split_ifs with h
      · rwa [k.zero w (h.1 ▸ f.snd_notMem), FiniteCoverTheory.Flags.flag_zero_add]
      · simpa using k.inCap w⟩
  have e : Q.widths S p C ⊓ GaussianFoundations.Flag.ind (Q.obey v y) = Q.widths (insert v.1 S) p (plus K C v y) := by
    rw [widths, widths, sections_plus k.toMarkedAt f.snd f.snd_notMem, inf_comm, ← inf_assoc]
    exact congrArg (· ⊓ _) (GaussianFoundations.Flag.ext fun t => by simp only [GaussianFoundations.Flag.inf_apply, GaussianFoundations.Flag.ind_apply]; split_ifs <;> simp)
  rw [gap_eq, e]
  linarith [len_widths k.small f.fst f.fst_notMem, len_widths m f.fst (by simp [f.ne, f.fst_notMem]), mean_av_plus k.toMarkedAt f.snd y]

theorem Smaller.J_sub_le (k : Q.Smaller S b C) (k' : Q.Smaller S b C') (f : Q.Frame S p v.1 c) (ny : Neutral y) (cap : y ∈ Set.Icc (GaussianFoundations.Flag.const (-a)) (GaussianFoundations.Flag.const 0))
    (ab : a ≤ b) {N : ℕ} {h ς : ℝ} (e : h * log v.1 = a)
    (th : ∀ i : ℕ × G, Thin (per 0 (log v.1) N h i) ∧ Q.slack c (per 0 (log v.1) N h i) ≤ ς)
    (agree : ∀ σ, (K.Split v.1 → σ = 1) → Q.Agree v C C' σ η) (hs : 0 < s) (σ : G) :
    (J (v.1, v.2 * σ) (translateAverage C' s σ) ((s : ℝ) • y) - J (v.1, v.2 * σ) (translateAverage C s σ) ((s : ℝ) • y)) / s ≤ a * (η + 2 * ς + a) := by
  have t (i) := (th i).1
  have a0 : 0 < a := e ▸ mul_pos (t (0, 1)).pos (log_pos f.snd)
  have a1 : a ≤ 1 := by nlinarith [k.le, S.card.cast_nonneg (α := ℝ)]
  obtain ⟨Γ, fix, fl, card, all⟩ : ∃ Γ : Finset G, (∀ σ ∈ Γ, K.Split v.1 → σ = 1) ∧
      Q.Fills (fibreAt (Q.place v)) (Finset.range N ×ˢ Γ) (per 0 (log v.1) N h) ((Q.curve v) a) ⊤ ∧
      Γ.card / Fintype.card G = weight K v ∧ GaussianFoundations.exc ⊤ ((Q.curve v) a) ≤ weight K v * a := by
    obtain ⟨φ, w, -⟩ := Q.isPlace f.snd
    have fl := fills_ord w t le_rfl ((zero_add _).trans e) a1
    rw [step_ord_of_nonpos f.snd le_rfl] at fl
    rw [GaussianFoundations.excess_of_ge₂ le_top, len_whole, total_eq, weight]
    split_ifs with split
    · refine ⟨{1}, by simp, ⟨le_top, (fl _).thin, fun i m => ?_, (fl _).onto⟩, by simp, ?_⟩
      · simpa [e] using Q.curve_vanish split (t i).toOk (Finset.mem_singleton.1 (Finset.mem_product.1 m).2) (e.trans_le a1)
      · exact sub_le_comm.1 (by simpa only [Nat.card_eq_fintype_card, div_eq_inv_mul] using Q.len_curve split a0.le a1)
    · rw [Q.curve_eq_ord_of_not_split split, Q.len_ord f.snd a0.le a1]
      exact ⟨.univ, by simp [split], fl _, by simp, by simp⟩
  have near {C} (k : Q.Smaller S b C) (i) := (f.gap_le k.small (t i) (inCap_widths (S := S) (C := C) f.fst) fun a pos => by
    simpa only [step_widths f.fst pos, horizontalVanishing_of_nonpos f.snd le_rfl, inf_top_eq, add_zero] using
      f.le_step_jets k.small (exp_pos _) _ a 0).trans (mul_le_mul_of_nonneg_left (th i).2 (t i).mass_pos.le)
  have n {C} (k : Q.Smaller S b C) : Neutral (Q.widths S p C) :=
    neutral_inf (neutral_indic k.small.ht_sections) (neutral_map Host.isEmb_left (Q.neutral_ord f.fst))
  have key := fl.gap_le_of_agree (by rw [sum_per t, card, e]) all (neutral_iff.1 (Q.neutral_curve f.snd) a) k.small k'.small (n k) (n k')
    (by rw [GaussianFoundations.Flag.Map.top, indic_top]; exact sup_le (inCap_widths f.fst).2 (inCap_widths f.fst).2) (fun i _ => near k i)
    (fun i _ => near k' i) fun i m => agree _ (fix _ (Finset.mem_product.1 m).2)
  have sub {y : GaussianFoundations.Flag (W.Sub Unit)} (h : GaussianFoundations.Flag.const (-a) ≤ y) : GaussianFoundations.Flag.ind (left ((Q.curve v) a)) ≤ GaussianFoundations.Flag.ind (Q.obey v y) :=
    indic_mono (by simpa only [add_neg_cancel, obey] using left_le_step h (Q.curve v) a)
  have k₁ := (gap_triangle (Q.widths S p C) (Q.widths S p C' ⊔ GaussianFoundations.Flag.ind (left ((Q.curve v) a))) (GaussianFoundations.Flag.ind (Q.obey v y))).trans
    (add_le_add key (gap_add_source ..))
  rw [gap_of_le (sub cap.1)] at k₁
  have k₂ := gap_anti_right (Q.widths S p C') (sub le_rfl)
  have k₃ := k'.gap_obey f (neutral_anchor (-a)) ⟨anchor_mono (neg_le_neg ab), anchor_mono (by linarith)⟩
  have k₄ := (energy_plus k'.toMarkedAt k'.neutral f.snd f.snd_notMem (neutral_anchor (-a)) one_pos 1).2
  simp only [translateAverage_one, GaussianFoundations.Flag.one_smul, J_anchor, mul_pow, size_sq_anchor, GaussianFoundations.Flag.mean_const, rate_one] at k₃ k₄
  have w := weight_pos (K := K) v
  have sz := pow_le_pow_left₀ (mul_nonneg w.le (GaussianFoundations.Flag.norm_nonneg y))
    (mul_le_mul_of_nonneg_left (size_le_of_inCap (FiniteCoverTheory.Flags.InCap.mono cap le_rfl a0.le) a0.le) w.le) 2
  refine le_of_mul_le_mul_left ?_ w
  rw [sub_div]
  linarith [k.gap_obey f ny (FiniteCoverTheory.Flags.InCap.mono cap (neg_le_neg ab) le_rfl), k'.gap_obey f ny (FiniteCoverTheory.Flags.InCap.mono cap (neg_le_neg ab) le_rfl),
    (energy_plus k.toMarkedAt k.neutral f.snd f.snd_notMem ny hs σ).2,
    (energy_plus k'.toMarkedAt k'.neutral f.snd f.snd_notMem ny hs σ).1,
    mul_le_of_le_one_right (mul_nonneg w.le (sq_nonneg a)) (weight_le (K := K) v)]

end FiniteCoverTheory.DivisibilityMarkings.Av.Surface
