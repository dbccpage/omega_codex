import Gln.GaussianModel.FiniteCovers.Averages.Calculus
import Gln.GaussianModel.FiniteCovers.Averages.Values.Defs

noncomputable section
namespace FiniteCoverTheory.Averages
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Real Set
open GaussianFoundations.Integers (PrimePlace)

variable {L : Lin} [World L] {Z Z' : Flow} {ι ι' : Type}

theorem count_thresholds {N : ℕ} {r : ℕ → ℝ} {w x : ℝ} (p : 0 < w) (h : ∀ a : ℕ, r a ∈ Ico (a * w) ((a + 1) * w)) (l : x ∈ Icc 0 (N * w)) :
    |(∑ a ∈ .range N, if r a < x then w else 0) - x| ≤ w := by
  suffices ∀ N : ℕ, |(∑ a ∈ .range N, if r a < x then w else 0) - min x (N * w)| ≤ w ∧ (N * w ≤ x → (∑ a ∈ .range N, if r a < x then w else 0) = N * w) by
    simpa only [min_eq_left l.2] using (this N).1
  intro n
  induction n with
  | zero => simp [l.1, p.le]
  | succ n ih =>
    obtain ⟨a, b⟩ := h n
    rw [Finset.sum_range_succ]; push_cast; rw [add_one_mul] at b ⊢
    generalize (∑ a ∈ .range n, if r a < x then w else 0) = s at *; generalize n * w = y at *; clear h l; grind

section
variable [LinearOrder ι] (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag) {r : ℝ} {i j : ι} {ζ : Z}

def below (i : ι) (ζ : Z) : ℝ := ∑ j ∈ W.index with j < i, W.κ j ζ

def slot (i : ι) (ζ : Z) : Set ℝ := Ico (below W i ζ) (below W i ζ + W.κ i ζ)

open Classical in
def pick (r : ℝ) (ζ : Z) : L.SubspaceFlag := if h : ∃ i : Tag W.index, r ∈ slot W i.val ζ then m h.choose.val ζ else 0

@[fun_prop] theorem measurable_below (i) : Measurable (below W i) := by unfold below; fun_prop

theorem below_add_le {s : Finset ι} (h : i ∈ s) (l : ∀ j ∈ W.index, j < i → j ∈ s) : below W i ζ + W.κ i ζ ≤ ∑ j ∈ s, W.κ j ζ := by
  rw [add_comm, below, ← Finset.sum_insert (f := (W.κ · ζ)) (by simp)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun _ _ _ => W.nonneg ..

variable {W} in
theorem slot_unique (a : i ∈ W.index) (b : j ∈ W.index) (h : r ∈ slot W i ζ) (k : r ∈ slot W j ζ) : i = j := by
  wlog l : i ≤ j generalizing i j
  · exact (this b a k h (le_of_not_ge l)).symm
  exact l.eq_of_not_lt fun l => (h.2.trans_le (below_add_le W (by grind) (by grind))).not_ge k.1

theorem pick_eq (a : i ∈ W.index) (h : r ∈ slot W i ζ) : pick W m r ζ = m i ζ := by
  have e : ∃ i : Tag W.index, r ∈ slot W i.val ζ := ⟨⟨i, a⟩, h⟩
  rw [pick, dite_eq_left e, slot_unique e.choose.mem a e.choose_spec h]

theorem pick_zero (h : ∀ i ∈ W.index, r ∉ slot W i ζ) : pick W m r ζ = 0 := dite_eq_right fun ⟨i, k⟩ => h _ i.mem k

theorem pick_cases (r ζ) : pick W m r ζ = 0 ∨ ∃ i ∈ W.index, W.κ i ζ ≠ 0 ∧ pick W m r ζ = m i ζ := by
  by_cases! h : ∃ i ∈ W.index, r ∈ slot W i ζ
  exacts [.inr (h.imp fun i ⟨a, h⟩ => ⟨a, fun e => by simp [slot, e] at h, pick_eq W m a h⟩), .inl (pick_zero W m h)]

theorem apply_pick {F : L.SubspaceFlag → ℝ} (e : F 0 = 0) (w r ζ) : w * F (pick W m r ζ) =
    ∑ i ∈ W.index, ((if r < below W i ζ + W.κ i ζ then w else 0) - if r < below W i ζ then w else 0) * F (m i ζ) := by
  have z (i) (n : r ∉ slot W i ζ) : r < below W i ζ + W.κ i ζ ↔ r < below W i ζ := by have := W.nonneg i ζ; grind [slot]
  by_cases! h : ∃ i ∈ W.index, r ∈ slot W i ζ
  · obtain ⟨i, a, h⟩ := h
    rw [Finset.sum_eq_single_of_mem i a fun j b n => by simp [z j fun k => n (slot_unique b a k h)]]; simp [pick_eq W m a h, h.2, h.1.not_gt]
  · rw [Finset.sum_eq_zero fun i a => by simp [z i (h i a)]]; simp [pick_zero W m h, e]

variable {m}

theorem sqMeasurable_pick (h : ∀ i, SqMeasurable (m i)) (r) : SqMeasurable (pick W m r) := by
  classical
  refine .choice (y := fun (S : Tag W.index → Prop) ζ => if h : ∃ i, S i then m h.choose.val ζ else 0) (i := fun ζ i => r ∈ slot W i.val ζ) (fun S => ?_)
    (by simp only [slot, mem_Ico]; fun_prop)
  split_ifs; exacts [h _, .const 0]

theorem exists_threshold (q : Onto Z Z') {J ρ δ w : ℝ} {e : Z → ℝ} (one : 1 ≤ J) (card : W.index.card ≤ J) (b : ∀ i ζ, ‖m i ζ‖ ≤ J) (p : 0 ≤ ρ) (d : 0 ≤ δ)
    (I : Integrable e) (l : ∫ ζ, e ζ ≤ δ) (o : 0 < w)
    (s : ∀ i ∈ W.index, ∀ ζ u, dist (q u) 1 ≤ ρ → |W.κ i (ζ * u) - W.κ i ζ| + W.κ i ζ * d2 (m i (ζ * u)) (m i ζ) ≤ e ζ) (x : ℝ) :
    ∃ r ∈ Ico x (x + w), IsAlmostTranslationInvariantOn q ρ (17 * J ^ 3 * δ / w) (pick W m r) := by
  have s₁ (i a ζ u k) := (le_add_of_nonneg_right (mul_nonneg (W.nonneg ..) (d2_nonneg ..))).trans (s i a ζ u k)
  have n (i a ζ) : 0 ≤ e ζ := (abs_nonneg _).trans (s₁ i a ζ 1 (by simpa))
  let ball (c e : ℝ) := (Icc (c - 2 * J * e) (c + 2 * J * e)).indicator fun _ => 2 * J
  let f (i ζ e r) := (slot W i ζ).indicator (fun _ => e / W.κ i ζ) r + ball (below W i ζ) e r + ball (below W i ζ + W.κ i ζ) e r
  have n₁ (c e r) : 0 ≤ ball c e r := indicator_nonneg (fun _ _ => by positivity) r
  have n₂ (i a ζ r) : 0 ≤ (slot W i ζ).indicator (fun _ => e ζ / W.κ i ζ) r := indicator_nonneg (fun _ _ => div_nonneg (n i a ζ) (W.nonneg ..)) r
  have n₃ (ζ r i a) : 0 ≤ f i ζ (e ζ) r := add_nonneg (add_nonneg (n₂ i a ..) (n₁ ..)) (n₁ ..)
  have i₁ (c e) : Integrable (ball c e) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have i₂ (i ζ) (c : ℝ) : Integrable ((slot W i ζ).indicator fun _ => c) := (integrableOn_const (by simp [slot])).integrable_indicator measurableSet_Ico
  have i₃ (i ζ e) : Integrable (f i ζ e) := ((i₂ ..).add (i₁ ..)).add (i₁ ..)
  have bound (ζ) : ∫ r, ∑ i ∈ W.index, f i ζ (e ζ) r ≤ W.index.card * (17 * J ^ 2 * e ζ) := by
    rw [integral_finsetSum _ fun _ _ => i₃ .., ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i a => ?_
    have z := n i a ζ
    have v (c) : ∫ r, ball c (e ζ) r = 8 * J ^ 2 * e ζ := by
      rw [integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le (by nlinarith), smul_eq_mul]; ring
    rw [integral_add ((i₂ ..).fun_add (i₁ ..)) (i₁ ..), integral_add (i₂ ..) (i₁ ..), v, v, slot, integral_indicator_const _ measurableSet_Ico]
    have := le_mul_of_one_le_left z (one_le_pow₀ (n := 2) one)
    by_cases k : W.κ i ζ = 0 <;> simp [k, W.nonneg, mul_div_cancel₀] <;> linarith
  have K := (I.const_mul (17 * J ^ 2)).const_mul W.index.card
  have M : Measurable fun x : (Z × ℝ) × ℝ => ∑ i ∈ W.index, f i x.1.1 x.2 x.1.2 := Finset.measurable_sum _ fun i _ => by
    simp only [f, ball, indicator_apply, slot, mem_Ico, mem_Icc]
    refine .add (.add (.ite ?_ ?_ ?_) (.ite ?_ ?_ ?_)) (.ite ?_ ?_ ?_) <;> (try rw [measurableSet_setOfPred]) <;> fun_prop
  replace M := (M.comp_aemeasurable (μ := volume.prod volume) (aemeasurable_id.prodMk I.aemeasurable.comp_fst)).aestronglyMeasurable
  have H : Integrable (fun x : Z × ℝ => ∑ i ∈ W.index, f i x.1 (e x.1) x.2) (volume.prod volume) := (integrable_prod_iff M).2
    ⟨.of_forall fun ζ => integrable_finsetSum _ fun i _ => i₃ i ζ (e ζ), K.mono' M.norm.integral_prod_right' <| .of_forall fun ζ =>
      (norm_integral_le_of_norm_le (integrable_finsetSum _ fun i _ => i₃ i ζ (e ζ)) (.of_forall fun r => by simp [abs_of_nonneg (Finset.sum_nonneg (n₃ ζ r))])).trans (bound ζ)⟩
  obtain ⟨r, k, le⟩ := exists_notMem_null_le_average (μ := volume.restrict (Ico x (x + w))) (by simpa) H.integral_prod_right.restrict
    ((ae_restrict_mem measurableSet_Ico).and (ae_restrict_of_ae H.prod_left_ae))
  replace k := of_not_not k
  refine ⟨r, k.1, _, k.2, le.trans ?_, fun ζ u k => ?_⟩
  · rw [setAverage_eq, volume_real_Ico_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, inv_mul_eq_div]
    grw [setIntegral_le_integral H.integral_prod_right (.of_forall fun r => integral_nonneg fun ζ => Finset.sum_nonneg (n₃ ζ r)), ← integral_prod_symm _ H,
      integral_prod _ H, integral_mono H.integral_prod_left K bound, integral_const_mul, integral_const_mul, l, card]
    exact le_of_eq (by ring)
  by_cases! x : ∃ i ∈ W.index, ¬(r ∈ slot W i (ζ * u) ↔ r ∈ slot W i ζ)
  · obtain ⟨i, a, x⟩ := x
    refine le_trans ?_ (Finset.single_le_sum (n₃ ζ r) a)
    have z := n i a ζ
    have : |below W i (ζ * u) - below W i ζ| ≤ J * e ζ := by
      grw [below, below, ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ _ fun j h => s₁ j (Finset.mem_filter.1 h).1 ζ u k,
        nsmul_eq_mul, Finset.card_filter_le, card]
    have e : ball (below W i ζ) (e ζ) r = 2 * J ∨ ball (below W i ζ + W.κ i ζ) (e ζ) r = 2 * J := by
      refine Or.imp (indicator_of_mem · _) (indicator_of_mem · _) ?_
      have a := s₁ i a ζ u k; have b := le_mul_of_one_le_left z one
      simp only [slot, mem_Ico, mem_Icc, mul_assoc] at x ⊢; generalize J * e ζ = y at *; clear * - x this a b z; grind
    have B (ζ) : ‖pick W m r ζ‖ ≤ J := by obtain e | ⟨i, -, -, e⟩ := pick_cases W m r ζ <;> simp [e, b, zero_le_one.trans one]
    grw [d2_le_norm_add, B, B]
    dsimp only [f]; rcases e with e' | e' <;> linarith [n₂ i a ζ r, n₁ (below W i ζ) (e ζ) r, n₁ (below W i ζ + W.κ i ζ) (e ζ) r]
  by_cases! h : ∃ i ∈ W.index, r ∈ slot W i ζ
  · obtain ⟨i, a, h⟩ := h
    refine le_trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (n₁ ..)) (n₁ ..)) (Finset.single_le_sum (n₃ ζ r) a)
    rw [pick_eq W m a h, pick_eq W m a ((x i a).2 h), indicator_of_mem h, le_div_iff₀' (by linarith [h.1, h.2])]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (s i a ζ u k)
  · rw [pick_zero W m h, pick_zero W m fun i a => (x i a).not.2 (h i a), d2_self]; exact Finset.sum_nonneg (n₃ ζ r)

end

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z) (W : Loads Z ι) (W' : Loads Z ι') {m : ι → Z → L.SubspaceFlag}
  {m' : ι' → Z → L.SubspaceFlag}

theorem _root_.GaussianFoundations.SlidingFunctions.Frobenius.d2_mixed_transport (h : ∀ i, BddFlags (m i)) (h' : ∀ i, BddFlags (m' i)) (t z) (e : W'.price = W.price) {f : Z → ℝ}
    (k : Confined f) (l : ∀ ζ (F : L.SubspaceFlag → ℝ), ∀ d ≥ 0, F 0 = 0 → (∀ y y', |F y - F y'| ≤ d2 y y' * d) →
      ∑ i ∈ W.index, W.κ i ζ * F (m i ζ) - ∑ i ∈ W'.index, W'.κ i ζ * F (m' i ζ) ≤ f ζ * d) :
    d2 (T.mixed W m t z) (T.mixed W' m' t z) ≤ T.total f z := by
  refine (T.isAverage W h t z).d2_le (T.isAverage W' h' t z) (T.total_nonneg (fun ζ => by simpa using l ζ 0 1) z) ?_
  generalize T.mixed W m t z = y; generalize T.mixed W' m' t z = y'
  let F (ω : PrimePlace L) (x) := response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) x y - response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) x y'
  have I {ι} (W : Loads Z ι) {m : ι → Z → L.SubspaceFlag} (h : ∀ i, BddFlags (m i)) (i) :
      Integrable (fun ω => W.κ i (T.θ ω * z⁻¹) * F ω (m i (T.θ ω * z⁻¹))) (weights D) := by
    simp only [F, mul_sub]; exact (T.integrable_respond (W.confined i) (h i) z y).sub (T.integrable_respond (W.confined i) (h i) z y')
  have E {ι} (W : Loads Z ι) {m : ι → Z → L.SubspaceFlag} (h : ∀ i, BddFlags (m i)) : ∫ ω, ∑ i ∈ W.index, W.κ i (T.θ ω * z⁻¹) * F ω (m i (T.θ ω * z⁻¹)) ∂weights D =
      ∑ i ∈ W.index, (T.respond (W.κ i) (m i) t z y - T.respond (W.κ i) (m i) t z y') := by
    refine (integral_finsetSum _ fun i _ => I W h i).trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [F, mul_sub]; exact integral_sub (T.integrable_respond (W.confined i) (h i) z y) (T.integrable_respond (W.confined i) (h i) z y')
  have i := integrable_finsetSum W.index fun i _ => I W h i
  have i' := integrable_finsetSum W'.index fun i _ => I W' h' i
  have := integral_mono (i.sub i') ((T.integrable_total k z).mul_const (d2 y y')) fun ω => l _ (F ω) _ (d2_nonneg ..) (by simp [F]) fun x x' =>
    le_trans (le_of_eq (by dsimp only [F]; congr 1; ring)) ((response_four_point ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) x x' y y').trans
      (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp)))
  rw [integral_sub' i i', E W h, E W' h', integral_mul_const] at this
  simp only [Frobenius.gain, Frobenius.total, e, Finset.sum_sub_distrib] at this ⊢; linarith

end FiniteCoverTheory.Averages
