import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.ThicknessBound

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {X : Primes}

namespace Theory
variable {I : Index} (T : Theory I X) {D : Div I X} {Q w w' u u' : I.K}

theorem le_coker_sq {N : I.Z} (h : D.Within Q) (hw : Q ^ 10 ≤ w) (hu : Q⁻¹ ≤ u) (hN : N ≠ 0) (le : w + N.size + N.size ≤ w')
    (lt : u < u') (p ξ δ) : ∃ v > u, 2 * (T.marking₂ p none δ).coker w' N (T.hat (T.piece D.B w' ξ u')) + T.corank D.B w' ξ u' ≤
      2 * (T.marking₂ p none (δ + K.log 2)).coker (w + N.size + N.size) (N * N) (T.hat (T.piece D.B (w + N.size + N.size) ξ v)) +
        T.corank D.B w ξ u := by
  obtain ⟨v₂, k, k₃⟩ := exists_between lt
  obtain ⟨v₁, k₁, k₂⟩ := exists_between k
  have s := N.size_nonneg
  have w₀ := (pow_pos h.below.pos 10).trans_le hw
  have a := T.gap_mul p none δ (N := N) (N' := N) (T.gen.smul_β_le (w := w) le_rfl) (T.piece_le_β D _ ξ v₁)
    (T.smul_piece_le D.B ξ le_rfl k₂) zero_le_one zero_le_one
  rw [one_add_one_eq_two, K.log_one, add_zero, T.hat_beta, T.hat_beta] at a
  have e (δ w v) (N : I.Z) := (T.marking₂ p none δ).coker_add_gap (w + N.size) N (T.hat (T.piece D.B (w + N.size) ξ v))
  simp only [add_sub_cancel_right, T.gap_hat_piece] at e
  have e₂ := e (δ + K.log 2) w v₂ (N * N)
  rw [Z.size_mul hN hN, ← add_assoc] at e₂
  have c {t v} (a : N.size ≤ t) (b : t ≤ w') (c : v < u') := (T.marking₂ p none δ).coker_le_of_le hN a (T.hat_le_β (T.piece_le_β D ..))
    (T.hat_mono (T.piece_mono D.B ξ b c))
  refine ⟨v₂, k, ?_⟩
  linarith [e δ w v₁ N, e δ (w + N.size) v₂ N, c (by linarith) le k₃,
    c (t := w + N.size) (by linarith) (by linarith) (k₂.trans k₃), T.corank_le h hw hu (le_add_of_nonneg_right s) k₁ ξ ξ,
    T.corank_le h (by linarith) (hu.trans k.le) le k₃ ξ ξ]

theorem h1_le_double (h : D.Within Q) (hw : Q ^ 100 ≤ w) (hu : 1 / 2 ≤ u) :
    T.h1 D.B (w + Q ^ 64) (u + Q⁻¹) ≤ T.h1 (.dvd D.s D.good 2) (2 * w) u + Q⁻¹ ^ 60 := by
  have hQ := h.large_bound
  have pos := hQ.pos
  have Q8 := hQ.up 1 8
  have Q10 := hQ.up 8 10
  have Q63 := hQ.up 10 63
  have Q64 := hQ.up 63 64
  have Obj29 := hQ.up 64 100
  obtain ⟨w₁, v, v', a₁, a₂, a₃, a₄, a₅, flat⟩ := exists_flat (w := w + Q ^ 8) (u := u) (t := 2 * Q) (e := Q⁻¹ ^ 60)
    (fun w v => 2 * T.reward D.s 1 w (0 - D.s.logCard) (T.piece D.B w 0 v) + T.corank D.B w 0 v) (by positivity) (inv_pos.2 pos)
    (hQ.pow (n := 62) (by simp)).one_le fun w' hw' v hv => by
      have := T.corank_nonneg D.B w' 0 v
      rw [show Q ^ 62 * Q⁻¹ ^ 60 = Q ^ 2 by field_simp]
      refine ⟨add_nonneg (mul_nonneg zero_le_two (T.reward_nonneg ..)) this, ?_⟩
      grw [T.reward_le _ _ _ h.below]
      linarith [T.h1_add_corank_le h.below (w := w') (by linarith) 0 v, T.h1_nonneg D.B w' v, hQ.up 1 2,
        mul_le_mul_of_nonneg_right (hu.trans hv.le) this]
  have wide : Q ^ 10 ≤ w₁ := by linarith
  have deep : Q⁻¹ ≤ v := by linarith [hQ.down 1 0]
  obtain ⟨Y, le, rank, -, Z, spans, earns⟩ := T.exists_wide (t := 2 * w - w₁) h wide deep ⟨by linarith, by linarith⟩ 1 0
  simp only [N.val_one, one_mul, add_sub_cancel] at le rank spans earns
  have b := T.reward_le_h1 D.good v zero_le_two (fun p k => by linarith [h.below p k]) le <|
    (spans.liouville (s := D.s) (c := 2) (δ := K.log 2 - D.s.logCard) (by simp)).scale (c := 2⁻¹) (ξ' := K.log 2) (by simp) (by simp)
  have c : T.reward D.s 1 (w₁ + 2 * Q) (0 - D.s.logCard) (T.piece D.B (w₁ + 2 * Q) 0 v') -
      T.reward D.s 2 (2 * w) (K.log 2 - D.s.logCard) Y - D.s.family.mean (fun p => (T.marking₂ p none (K.log 2 - D.s.logCard)).gap (T.hat Y) Z) ≤
      (T.corank D.B w₁ 0 v - T.corank D.B (w₁ + 2 * Q) 0 v') / 2 := by
    rw [Pretheory.reward, Pretheory.reward, ← D.s.family.mean_sub, ← D.s.family.mean_sub]
    refine D.s.family.mean_le fun p hp => ?_
    have size : (p.pow 1).size ≤ Q := by simpa [P.size_pow] using h.below p (by simpa using hp)
    have sq := Index.Z.size_mul_le (p.pow 1) (p.pow 1)
    obtain ⟨v₂, lt, k⟩ := T.le_coker_sq (w' := w₁ + 2 * Q) h wide deep (p.pow_ne_zero 1) (by linarith) a₄ p 0 (0 - D.s.logCard)
    rw [show 0 - D.s.logCard + K.log 2 = K.log 2 - D.s.logCard by ring] at k
    linarith [(earns p (K.log 2 - D.s.logCard) (w₁ + (p.pow 1).size + (p.pow 1).size) v₂ (p.pow 1 * p.pow 1) (by simp) (by linarith)
      (by linarith) lt).trans <| (Rank.coker_le_add _ _ _ (T.hat Y) _).trans <| add_le_add (Rank.coker_le_of_dvd _ _ _
        ((p.pow_mul_dvd zero_le_one zero_le_one).trans (p.pow_dvd_pow one_add_one_eq_two.le)) (by simp)) le_rfl]
  have below := h.below.mono (m' := w₁) (by linarith)
  have v₀ : 0 ≤ v := by linarith
  linarith [T.h1_eq_reward below 0 v, T.h1_anti D.B (w + Q ^ 64) (a₄.trans a₅).le, T.h1_anti (.dvd D.s D.good 2) (2 * w) a₃.le,
    T.h1_anti_width (w' := w + Q ^ 64) below (by linarith) v₀, mul_le_mul_of_nonneg_left rank v₀, pow_pos (inv_pos.2 pos) 60]

theorem le_h1_double (h : D.Within Q) (hU : I.logU ≤ Q) (many : (Q ^ 2).log ≤ D.s.logCard) (few : D.s.logCard ≤ Q) (hw : Q ^ 100 ≤ w)
    (hw' : w + Q ^ 65 ≤ w') (hu : 1 / 2 ≤ u) (hu' : u + 7 * Q⁻¹ ≤ u') (one : u' ≤ 1) (le : Q⁻¹ ^ 50 ≤ T.h1 D.B w' u') :
    Q⁻¹ ^ 50 < T.h1 (.dvd D.s D.good 2) (2 * w) u / 2 := by
  have hQ := h.large_bound
  have pos := hQ.pos
  have q := inv_pos.2 pos
  by_contra! no
  have thin : T.Thin D Q (w + Q ^ 64) (u + Q⁻¹) := ⟨h, hU, many, few, by linarith [hQ.up 1 100, hQ.up 1 64], by linarith, by linarith,
    by linarith [T.h1_le_double h hw hu, hQ.down 50 49, hQ.down 60 49, pow_pos q 49]⟩
  exact thin.h1_lt.not_ge <| le.trans <| (T.h1_anti _ _ (by linarith)).trans <| T.h1_anti_width
    (h.below.mono (by linarith [thin.le_w, pow_pos pos 17])) (by linarith [hQ.up 17 65, hQ.up 64 65, pow_pos pos 65]) (by linarith)

end Theory

namespace Arithmetic
variable (A : Arithmetic X)

def H1 (s : Finset ℕ) (k : ℕ) (w u : ℝ) : ℝ := A.H0 s k (w * k) u / k + (∑ p ∈ s, Real.log p) / s.card - u * w

theorem is_H1_mul {I : Index} {D : Div I X} {k : I → ℕ} {W v : I → ℝ} {w u} (hk : ∀ i, I.U i = k i) (hw : I.IsTameRepresentative W w) (hu : I.IsTameRepresentative v u)
    (h : D.Below w) {n : ℕ} (hn : 0 < n) :
    I.IsTameRepresentative (fun i => A.H1 (D.s.set i) (n * k i) (W i) (v i)) ((A.theory I).h1 (.dvd D.s D.good n) (n * w) u / n) := by
  have := h.pos
  have pos (i) : (k i : ℝ) ≠ 0 := hk i ▸ (I.U_pos i).ne'
  have a := A.is_H0 D.s D.good (k := fun i => n * k i) (W := fun i => W i * ↑(n * k i))
    ((I.is_natCast n).congr (.of_forall fun i => by simp [hk, pos i]))
    (((I.is_natCast n).mul hw).congr (.of_forall fun i => by rw [hk, eq_div_iff (pos i)]; push_cast; ring)) hu (by positivity)
  convert ((a.div (I.is_natCast n) (by positivity)).add (D.s.is_mean (r := fun _ p => Real.log p) fun p _ => p.is_log)).sub (hu.mul hw) using 1
  · ext i
    simp only [H1, hk, Nat.cast_mul]
    ring
  · rw [Pretheory.h1, Theory.degree_dvd _ _ (by positivity) fun p k => by grw [h p k], Marking.dvd_width, box_zero,
      Rank.dim_β _ (by positivity)]
    field_simp
    ring

theorem is_H1 {I : Index} {D : Div I X} {k : I → ℕ} {W v : I → ℝ} {w u} (hk : ∀ i, I.U i = k i) (hw : I.IsTameRepresentative W w) (hu : I.IsTameRepresentative v u)
    (h : D.Below w) : I.IsTameRepresentative (fun i => A.H1 (D.s.set i) (k i) (W i) (v i)) ((A.theory I).h1 D.B w u) := by
  simpa using A.is_H1_mul hk hw hu h one_pos

theorem step : ∃ n : ℕ, ∀ (Q : ℝ) (k : ℕ) (s : Finset ℕ) (w w' u u' : ℝ), n + 1 ≤ Q → Real.log k ≤ Q →
    (∀ p ∈ s, X.Good p ∧ Real.log Q ≤ p ∧ Real.log p ≤ Q) → Q ^ 2 ≤ s.card → Q ^ 100 ≤ w → w + Q ^ 65 ≤ w' → w' ^ (n + 1) ≤ k →
    1 / 2 ≤ u → u + 7 * Q⁻¹ ≤ u' → u' ≤ 1 → Q⁻¹ ^ 50 ≤ A.H1 s k w' u' → Q⁻¹ ^ 50 ≤ A.H1 s (2 * k) w u := by
  by_contra! no
  choose Q k s w w' u u' hQ hk hs card hw hw' tame hu hu' one old new using no
  have Q₁ (n) : 1 ≤ Q n := le_trans (by simp) (hQ n)
  have Q₀ (n) : 0 < Q n := one_pos.trans_le (Q₁ n)
  have Qw (n) : Q n ≤ w n := (le_self_pow₀ (Q₁ n) (by simp)).trans (hw n)
  have ww (n) : w n ≤ w' n := by linarith [hw' n, pow_pos (Q₀ n) 65]
  have w₁ (n) : 1 ≤ w' n := (Q₁ n).trans ((Qw n).trans (ww n))
  have Qk (n) : Q n ≤ k n := (Qw n).trans <| (ww n).trans <| (le_self_pow₀ (w₁ n) (by simp)).trans (tame n)
  have lim : Tendsto Q (hyperfilter ℕ) atTop :=
    (tendsto_atTop_mono (fun n => by linarith [hQ n]) tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop
  let I : Index := ⟨ℕ, hyperfilter ℕ, fun n => k n, fun n => (Q₁ n).trans (Qk n), tendsto_atTop_mono Qk lim⟩
  have t : I.Tame w' := fun c hc => ((eventually_ge_atTop ⌈c⁻¹⌉₊).filter_mono Nat.hyperfilter_le_atTop).mono fun (n : ℕ) h => by
    have := zero_le_one.trans (w₁ n)
    rw [abs_of_nonneg this, ← Real.rpow_inv_le_iff_of_pos this (I.U_pos n).le hc]
    refine le_trans ?_ (tame n)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (w₁ n) (Nat.ceil_le.1 (by omega))
  have is {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n ∧ f n ≤ w' n) : I.IsTameRepresentative f (I.st f) :=
    (t.of_le (.of_forall fun n => (abs_of_nonneg (h n).1).trans_le (h n).2)).is
  have iQ := is fun n => ⟨(Q₀ n).le, (Qw n).trans (ww n)⟩
  have iw := is fun n => ⟨(Q₀ n).le.trans (Qw n), ww n⟩
  have iu := is (f := u) fun n => by constructor <;> linarith [hu n, hu' n, one n, w₁ n, inv_pos.2 (Q₀ n)]
  have iu' := is (f := u') fun n => by constructor <;> linarith [hu n, hu' n, one n, w₁ n, inv_pos.2 (Q₀ n)]
  have large := iQ.large_iff.2 lim
  have iq := iQ.inv large.pos.ne'
  let S : PrimeSet I := ⟨s, fun n => by simpa using (pow_pos (Q₀ n) 2).trans_le (card n), fun n p h => X.prime (hs n p h).1,
    fun p h => iQ.tame.of_le (.of_forall fun n => (abs_of_nonneg (Real.log_natCast_nonneg _)).trans_le (hs n _ (h n)).2.2)⟩
  have mem {p : I.P} (h : p ∈ S) := Eventually.mono h fun n => hs n (p.out n)
  let D : Div I X := ⟨S, fun p h => (mem h).mono fun _ h => h.1⟩
  have within : D.Within (I.st Q) := ⟨fun p h => p.is_log.large_iff.2 <| Real.tendsto_log_atTop.comp <|
    tendsto_atTop_mono' _ ((mem h).mono fun _ h => h.2.1) (Real.tendsto_log_atTop.comp lim),
    fun p h => p.is_log.le iQ ((mem h).mono fun _ h => h.2.2)⟩
  have below := within.below.mono (iQ.le iw (.of_forall Qw))
  have few (n) : Real.log (s n).card ≤ Q n := by
    rw [Real.log_le_iff_le_exp ((pow_pos (Q₀ n) 2).trans_le (card n)), ← Nat.le_floor_iff (by positivity)]
    exact (Finset.card_le_card fun p h => Finset.mem_Icc.2 ⟨(S.prime n p h).one_le,
      Nat.le_floor (Real.le_exp_of_log_le (hs n p h).2.2)⟩).trans (by simp)
  have := (A.theory I).le_h1_double within (I.isTameRepresentative_logU.le iQ (.of_forall hk))
    (((iQ.pow 2).log (pow_pos large.pos 2)).le S.is_logCard (.of_forall fun n => Real.log_le_log (pow_pos (Q₀ n) 2) (card n)))
    (S.is_logCard.le iQ (.of_forall few)) ((iQ.pow 100).le iw (.of_forall hw)) ((iw.add (iQ.pow 65)).le t.is (.of_forall hw'))
    ((I.is_one.div (I.is_ofNat 2) two_ne_zero).le iu (.of_forall hu)) ((iu.add ((I.is_ofNat 7).mul iq)).le iu' (.of_forall hu'))
    (iu'.le I.is_one (.of_forall one))
    ((iq.pow 50).le (A.is_H1 (k := k) (fun _ => rfl) t.is iu' (below.mono (iw.le t.is (.of_forall ww)))) (.of_forall old))
  obtain ⟨n, h⟩ := ((iq.pow 50).eventually_lt (A.is_H1_mul (k := k) (fun _ => rfl) iw iu below two_pos) (mod_cast this)).exists
  exact h.not_gt (new n)

theorem ladder : ∃ c > (0 : ℝ), ∀ᶠ Q : ℝ in atTop, ∀ (k J : ℕ) (s : Finset ℕ) (w u : ℝ), 2 * Real.log k ≤ Q → 100 * J ≤ Q →
    (∀ p ∈ s, X.Good p ∧ Real.log Q ≤ p ∧ Real.log p ≤ Q) → Q ^ 200 ≤ s.card → Q ^ 200 ≤ w → w ≤ k ^ c → u ∈ Set.Icc (3 / 4) 1 →
    Q⁻¹ ^ 50 ≤ A.H1 s k w u → Q⁻¹ ^ 50 ≤ A.H1 s (2 ^ J * k) ((1 - 10 * J / Q) * w) (u - 10 * J / Q) := by
  obtain ⟨n, step⟩ := A.step
  refine ⟨(↑(n + 1))⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (n + 1 : ℝ), eventually_ge_atTop 2] with Q hn two k J s w u hk hJ hs card hw tame hu h
  have w₀ : 0 < w := lt_of_lt_of_le (by positivity) hw
  have pow (a b : ℕ) (h : a ≤ b) : Q ^ a ≤ Q ^ b := pow_le_pow_right₀ (by linarith) h
  rw [Real.le_rpow_inv_iff_of_pos w₀.le (by positivity) (by positivity), Real.rpow_natCast] at tame
  have k₀ : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) tame
  induction J with
  | zero => simpa using h
  | succ J ih =>
    rw [Nat.cast_succ] at hJ ⊢
    have a : 0 ≤ 10 * J / Q := by positivity
    have b : 10 * (J + 1) / Q ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
    have c : Q ^ 65 ≤ w / Q := by rw [le_div_iff₀ (by positivity)]; linarith [pow 66 200 (by simp)]
    rw [pow_succ' 2, mul_assoc]
    refine step Q _ s _ _ _ _ hn ?_ hs ((pow _ _ (by simp)).trans card) ?_ ?_ ?_ (by linarith [hu.1]) ?_ (by linarith [hu.2]) (ih (by linarith))
    · push_cast
      rw [Real.log_mul (by positivity) k₀.ne', Real.log_pow]
      grw [Real.log_le_sub_one_of_pos two_pos]
      linarith
    · have : 2 * Q ^ 100 ≤ Q * Q ^ 100 := by gcongr
      linarith [pow 101 200 (by simp), mul_le_mul_of_nonneg_right b w₀.le]
    · linear_combination c + 9 * (by positivity : 0 ≤ w / Q)
    · refine le_trans (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity))) w₀.le)
        (mul_le_of_le_one_left w₀.le (by linarith)) _) (tame.trans ?_)
      exact mod_cast Nat.le_mul_of_pos_left _ (by positivity)
    · linear_combination 3 * (by positivity : 0 ≤ Q⁻¹)

end Arithmetic
end FiniteCoverTheory.DivisibilityMarkings
