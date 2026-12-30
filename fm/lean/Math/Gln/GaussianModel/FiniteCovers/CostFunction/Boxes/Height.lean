import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Symmetry

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

namespace Cost.Box
omit [Sheaves L] [Places L]

theorem exists_diagonal {A B : ℕ → L.Sub Unit} (a : Antitone A) (b : Antitone B) (x : ∀ i j, Bdl (A i ⊓ B j)) {V : L.Sub Unit} {k : ℕ}
    (v : ∀ i ≤ k, A i ⊓ B (k - i) ≤ V) : ∀ l ≤ k, ∃ S, Bdl S ∧ A l ⊓ B (k - l) ≤ S ∧ S ≤ B (k - l) ∧ S ≤ V ∧
      rk S = ∑ i ∈ Finset.range (l + 1), rk (A i ⊓ B (k - i)) - ∑ i ∈ Finset.range l, rk (A (i + 1) ⊓ B (k - i)) ∧
      ht S ≤ ∑ i ∈ Finset.range (l + 1), ht (A i ⊓ B (k - i)) - ∑ i ∈ Finset.range l, ht (A (i + 1) ⊓ B (k - i))
  | 0, h => ⟨_, x 0 k, le_rfl, inf_le_right, v 0 h, by simp, by simp⟩
  | l + 1, h => by
    obtain ⟨S, s, lo, hi, le, r, e⟩ := exists_diagonal a b x v l (by omega)
    have i : S ⊓ (A (l + 1) ⊓ B (k - (l + 1))) = A (l + 1) ⊓ B (k - l) :=
      le_antisymm (le_inf (inf_le_of_right_le inf_le_left) (inf_le_of_left_le hi))
        (le_inf ((inf_le_inf_right _ (a l.le_succ)).trans lo) (inf_le_inf_left _ (b (by omega))))
    have r' := rk_sup_add_inf S (A (l + 1) ⊓ B (k - (l + 1)))
    have e' := ht_sup_add_inf s (x (l + 1) (k - (l + 1)))
    rw [i] at r' e'
    refine ⟨_, Bdl.sup s (x _ _), le_sup_right, sup_le (hi.trans (b (by omega))) inf_le_right, sup_le le (v _ h), ?_, ?_⟩ <;>
      simp only [Finset.sum_range_succ] at * <;> linarith

theorem mul_ht_le {X K : L.Sub Unit} (x : Bdl X) (k : Bdl K) {r e l : ℝ} (r1 : r ≤ 1) (p : 0 ≤ l)
    (h : ∀ a, rk (X ⊓ GaussianFoundations.step ⊥ K a) ≤ r * rk (GaussianFoundations.step ⊥ K a)) (big : r * rk K - e ≤ rk (X ⊓ K)) : r * ht K - ht (X ⊓ K) ≤ h1 ⊥ K l + e * l := by
  have s : IsSubbundlePair ⊥ K := ⟨Bdl.bot, k, bot_le⟩
  have s' : IsSubbundlePair ⊥ (X ⊓ K) := ⟨Bdl.bot, Bdl.inf x k, bot_le⟩
  have i {Y : L.Sub Unit} (s : IsSubbundlePair ⊥ Y) : IntervalIntegrable (fun u => rk (GaussianFoundations.step ⊥ Y (-u))) volume 0 l :=
    Monotone.intervalIntegrable fun _ _ h => rk_mono (step_anti s (neg_le_neg h))
  have f {Y : L.Sub Unit} (s : IsSubbundlePair ⊥ Y) : h0 ⊥ Y l = ∫ u in 0..l, rk (GaussianFoundations.step ⊥ Y (-u)) := by
    simpa [rk_bot, (slopesLe_bot Y).h0_eq s (w := 0)] using h0_sub_h0 s 0 l
  have a : h0 ⊥ (X ⊓ K) l ≤ r * h0 ⊥ K l := by
    rw [f s, f s', ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono p (i s') ((i s).const_mul r) fun u =>
      (rk_mono (le_inf ((GaussianFoundations.step_le s' _).trans inf_le_left) (step_mono s' s le_rfl inf_le_right _))).trans (h _)
  have b := h0_sub_h1 ⊥ K l
  have c := h0_sub_h1 ⊥ (X ⊓ K) l
  simp only [ht_bot, rk_bot] at b c
  rw [eq_add_of_sub_eq b] at a
  nlinarith [h1_nonneg s l, h1_nonneg s' l]

theorem integrates_Ioc {g : ℝ → ℝ} {a b : ℝ} (l : a ≤ b) (i : IntervalIntegrable g volume a b) : Integrates ((Ioc a b).indicator g) (∫ t in a..b, g t) :=
  ⟨(integrable_indicator_iff measurableSet_Ioc).2 i.1, by rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le l]⟩

end Cost.Box

namespace Marking
variable {P : Plane L Z} (M : Marking P) {w : ℕ} {t : ℝ}

theorem multiples_le_V' {s : Nat.Primes →₀ ℝ} (p : 0 ≤ s) (l : t + w ≤ s.sum fun _ a => a) (n : t ≤ 0) : M.multiples w s ≤ M.V w t := by
  refine le_trans ?_ (le_reg (M.tame_span w) t)
  split_ifs
  · exact le_top
  · linarith
  · exact le_lub (fun s : {s : Nat.Primes →₀ ℝ // 0 ≤ s ∧ w - -t ≤ s.sum fun _ a => a} => M.multiples w s) ⟨s, p, by linarith⟩

variable (m : mass M.ψ < w)
include m

theorem exists_spans (b : Bdl (M.poly w)) {η : ℝ} (p : 0 < η) : ∃ Ξ : ℕ → L.Sub Unit, (∀ k, Bdl (Ξ k)) ∧
    (∀ n, ∑ k ∈ Finset.range n, ht (Ξ k) ≤ 2 * n * ht (M.poly w)) ∧
      ∀ k : ℕ, ∀ t ∈ Ioc (k * η - w) ((k + 1) * η - w), t ∈ Ioc (-mass M.ψ) 0 → Ξ k ≤ M.V w t ∧ rk (M.V w (t + 2 * η)) ≤ rk (Ξ k) := by
  have w0 : (0 : ℝ) < w := (integral_nonneg M.profile.nonneg).trans_lt m
  obtain ⟨q, q', ne⟩ := exists_pair_ne Nat.Primes
  let A (i : ℕ) := M.poly w ⊓ P.mult w q (i * η)
  let B (j : ℕ) := P.mult w q' (j * η)
  have neu (q s) : Neutral (P.mult w q s) := P.neutral_of_const (P.const_mult ..)
  have bA i : Bdl (A i) := Bdl.inf b (neu ..).1
  have hX i j : ht (A i ⊓ B j) ≤ ht (M.poly w) := (ht_inf_neutral (bA i) (neu ..)).trans (ht_inf_neutral b (neu ..))
  have bX i j : Bdl (A i ⊓ B j) := Bdl.inf (bA i) (neu ..).1
  have eX (i j : ℕ) : ∃ s : Nat.Primes →₀ ℝ, 0 ≤ s ∧ (s.sum fun _ a => a) = (i + j : ℕ) * η ∧ A i ⊓ B j = M.multiples w s := by
    have z (i : ℕ) : 0 ≤ i * η := by positivity
    refine ⟨.single q (i * η) + .single q' (j * η), add_nonneg (Finsupp.single_nonneg.2 (z i)) (Finsupp.single_nonneg.2 (z j)), ?_, ?_⟩
    · rw [Finsupp.sum_add_index' (by simp) (by simp)]; simp [-Finsupp.single_mul, add_mul]
    · rw [multiples, Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      have := P.van_add w (P.regular_prime q (i * η)) (P.regular_prime q' (j * η)) (P.coprime_prime ne _ _)
      simp only [A, B, Plane.mult, Plane.prime, max_eq_left (z _)] at this ⊢
      rw [this, inf_assoc]
  let h (k : ℕ) := (∫ x, max (w - k * η + x) 0 ∂M.law) / w
  have rX i j : rk (A i ⊓ B j) = h (i + j) := by
    obtain ⟨s, z, d, e⟩ := eX i j
    have m0 : mass (0 : Z → ℝ) = 0 := by simp [mass]
    have := M.rk_multiples (w := w) (β := 0) ⟨⟨le_rfl, lowerSemicontinuous_const, by simp [Pi.zero_def], .zero⟩, by simp, by simpa [m0]⟩ z
    rw [P.K_zero, inf_top_eq, m0, d, sub_zero] at this
    simp only [h, ← this, e]; field_simp
  let V (k : ℕ) := (Finset.Iic (k + 1)).sup fun i => A i ⊓ B (k + 1 - i)
  choose Ξ bd _ _ le r e using fun k : ℕ => Cost.Box.exists_diagonal (A := A) (B := B) (V := V k) (k := k + 1)
    (fun _ _ _ => inf_le_inf_left _ (P.mult_anti _ _ (by gcongr))) (fun _ _ _ => P.mult_anti _ _ (by gcongr)) bX
    (fun i l => Finset.le_sup (f := fun i => A i ⊓ B (k + 1 - i)) (by simpa)) _ le_rfl
  refine ⟨Ξ, bd, fun n => ?_, fun k t i j => ⟨(le k).trans (Finset.sup_le fun l o => ?_), ?_⟩⟩
  · let G (k : ℕ) := ∑ i ∈ Finset.range k, ht (A (i + 1) ⊓ B (k - i))
    have a k : ht (Ξ k) ≤ G k - G (k + 1) + 2 * ht (M.poly w) := by
      have := e k
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at this
      simp only [Nat.add_sub_add_right] at this
      linarith [hX 0 (k + 1 - 0), hX (k + 1) (k - k)]
    have z : 0 ≤ G n := Finset.sum_nonneg fun _ _ => ht_nonneg (bX ..)
    refine (Finset.sum_le_sum fun k _ => a k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_sub', show G 0 = 0 by simp [G]]; simp; linarith
  · obtain ⟨s, z, d, e⟩ := eX l (k + 1 - l)
    refine e ▸ M.multiples_le_V' z ?_ j.2
    rw [d, Nat.add_sub_cancel' (Finset.mem_Iic.1 o)]; push_cast; linarith [i.2]
  · rw [r, Finset.sum_eq_card_nsmul (b := h (k + 1)) fun i o => by rw [rX]; congr 1; simp at o; omega,
      Finset.sum_eq_card_nsmul (b := h (k + 2)) fun i o => by rw [rX]; congr 1; simp at o; omega]
    have id : Integrable (fun x : ℝ => x) M.law := .of_mem_Icc _ _ aemeasurable_id M.ae_law
    have f (c : ℝ) : Integrable (fun x => max (c + x) 0) M.law := ((integrable_const c).add id).pos_part
    simp only [h, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc, ← sub_div]
    rw [le_div_iff₀' w0, M.rk_V m (by linarith [j.1]), ← integral_const_mul, ← integral_const_mul, ← integral_sub ((f _).const_mul _) ((f _).const_mul _),
      ← integral_indicator measurableSet_Ici]
    refine integral_mono (((integrable_const _).add id).indicator measurableSet_Ici) (((f _).const_mul _).sub ((f _).const_mul _)) fun x => ?_
    push_cast
    by_cases l : t + 2 * η ≤ x
    · rw [indicator_of_mem (mem_Ici.2 l), max_eq_left (by linarith [i.1]), max_eq_left (by linarith [i.1])]; linarith
    · rw [indicator_of_notMem (by simpa using l), sub_nonneg]; gcongr <;> linarith

theorem height_V_le (b : Bdl (M.poly w)) : (M.V w).height ≤ .ofReal (2 * w * ht (M.poly w)) := by
  have w0 : (0 : ℝ) < w := (integral_nonneg M.profile.nonneg).trans_lt m
  let η (n : ℕ) : ℝ := w / (n + 1 : ℕ)
  have p n : 0 < η n := by positivity
  have ew n : (n + 1 : ℕ) * η n = w := by simp only [η]; field_simp
  choose Ξ bd s near using fun n => M.exists_spans m b (p n)
  let I (n k : ℕ) := Ioc (k * η n - w) ((k + 1) * η n - w)
  let f (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range (n + 1), (I n k).indicator (fun _ => extendedHeight (Ξ n k)) t
  have me n k : Measurable ((I n k).indicator fun _ => extendedHeight (Ξ n k)) := measurable_const.indicator measurableSet_Ioc
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (f := f) (u := atTop) fun n => Finset.measurable_sum _ fun k _ => me n k).trans
    (liminf_le_of_frequently_le' (.of_forall fun n => ?_)))
  · have c := Antitone.countable_not_continuousAt (f := fun t => rk (M.V w t)) fun _ _ h => rk_mono ((M.V w).antitone h)
    filter_upwards [c.ae_notMem volume, volume.ae_ne (-mass M.ψ)] with t c ne
    rcases ne.lt_or_gt with l | l
    · simp [M.V_of_le w l.le]
    rcases lt_or_ge 0 t with u | u
    · simp [M.V_of_pos w u]
    have ex n : ∃ k ∈ Finset.range (n + 1), t ∈ I n k := by
      obtain ⟨k, e⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos (by linarith : 0 < t + w) (p n)))
      have := (Nat.ceil_eq_iff k.succ_ne_zero).1 e
      simp only [Nat.succ_sub_one, Nat.cast_succ, lt_div_iff₀ (p n), div_le_iff₀ (p n)] at this
      refine ⟨k, Finset.mem_range.2 (Nat.cast_lt.1 (lt_of_mul_lt_mul_right ?_ (p n).le)), by linarith, by linarith⟩
      linarith [ew n]
    choose k o i using ex
    have z : Tendsto (fun n => t + 2 * η n) atTop (𝓝 t) := by
      simpa [η] using (((tendsto_const_div_atTop_nhds_zero_nat (w : ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul 2).const_add t
    have e : Tendsto (fun n => Ξ n (k n)) atTop (𝓝 (M.V w t)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (g := fun n => rk (M.V w t) - rk (M.V w (t + 2 * η n))) (fun _ => dist_nonneg) (fun n => ?_)
        (by simpa using ((not_not.1 c).tendsto.comp z).const_sub (rk (M.V w t))))
      have := near n _ t (i n) ⟨l, u⟩
      rw [GaussianFoundations.dist_of_le this.1]; linarith [this.2]
    refine (le_liminf_iff).2 fun y l => (e.eventually (lowerSemicontinuous_eheight _ y l)).mono fun n l => l.trans_le ?_
    exact (indicator_of_mem (i n) fun _ => extendedHeight (Ξ n (k n))).ge.trans
      (Finset.single_le_sum (f := fun k => (I n k).indicator (fun _ => extendedHeight (Ξ n k)) t) (by simp) (o n))
  · rw [lintegral_finsetSum _ fun k _ => me n k]
    have e k : ∫⁻ t, (I n k).indicator (fun _ => extendedHeight (Ξ n k)) t = .ofReal (ht (Ξ n k) * η n) := by
      rw [lintegral_indicator_const measurableSet_Ioc, eht_eq_ofReal_of_finiteHeight (bd n k), Real.volume_Ioc, ← ENNReal.ofReal_mul (ht_nonneg (bd n k))]; ring_nf
    simp only [e]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (ht_nonneg (bd n k)) (p n).le, ← Finset.sum_mul, ← ew n]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [s n (n + 1), p n])

omit m in
theorem Free.mul_ht_le {M : Marking P} {ψ : Z → ℝ} (f : M.Free w ψ) (k : Bdl (P.K w ψ)) (b : Bdl (M.V w t)) {l : ℝ} (p : 0 ≤ l) :
    M.law.real (Ici t) * ht (P.K w ψ) - ht (M.V w t ⊓ P.K w ψ) ≤ h1 ⊥ (P.K w ψ) l + mass M.ψ / w * l := by
  have m0 : 0 ≤ mass M.ψ := integral_nonneg M.profile.nonneg
  have m := f.lt
  have w0 := m0.trans_lt m
  have s : IsSubbundlePair ⊥ (P.K w ψ) := ⟨Bdl.bot, k, bot_le⟩
  have r1 : M.law.real (Ici t) ≤ 1 := measureReal_le_one
  refine Cost.Box.mul_ht_le b k r1 p (fun a => M.rk_V_inf_le m t (P.rat_step P.Rat.bot (P.rat_K w ψ) s a) (on_step s (On _).bot (P.on_K w ψ) a)) ?_
  have e := f.hasShare t isOpen_univ
  simp only [indicator_univ, excess_eq_rank_sub_rank_inf₂, cork, GaussianFoundations.rk_top, Nat.card_unique, Nat.cast_one] at e
  suffices M.law.real (Ici t) - rk (M.V w t) ≤ mass M.ψ / w by linarith
  rw [le_div_iff₀ w0]
  rcases le_or_gt t (-mass M.ψ) with h | h
  · simp only [M.V_of_le w h, GaussianFoundations.rk_top, Nat.card_unique, Nat.cast_one]; nlinarith
  have := setIntegral_mono_ae (s := Ici t) (μ := M.law) (f := fun _ => w - mass M.ψ) (g := fun x => w + x) (integrable_const _).integrableOn
    ((integrable_const _).add (.of_mem_Icc _ _ aemeasurable_id M.ae_law)).integrableOn (M.ae_law.mono fun x h => by linarith [h.1])
  rw [← M.rk_V m h, setIntegral_const, smul_eq_mul] at this
  nlinarith

end Marking
end FiniteCoverTheory
