import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.Stage
import Gln.GaussianModel.FiniteCovers.GenericPrime.Defs

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Isolation Entropy Filter Real MeasureTheory
open Set hiding pair_comm
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z}

namespace Descent

theorem Family.le_var {ψ : Z → ℝ} {T : Type} [Fintype T] [Nonempty T] (F : Family P ψ T) (pos : 0 < mass ψ) {x : L.SubspaceFlag} (c : x.In P.ConstW) (m : x.mean = 0)
    (h : ∀ z, ψ z ≠ 0 → 1 / 4 ≤ pair x (F.m z)) : 1 ≤ 16 * ‖x‖ ^ 2 * F.var := by
  have o : IsOpenProfile ψ := F.ψ_eq (Classical.arbitrary T) ▸ Marking.profile _
  have i (t) := ((F.M t).stepwise.comp x.meanOn).integrable o.profile.integrable
  have a : 𝔼 t, ∫ z, ψ z * x.meanOn ((F.M t).N z) ≤ 𝔼 t, (2 * ‖x‖ ^ 2 * (F.M t).var + 1 / 8) := Finset.expect_le_expect fun t _ => by
    have := (F.M t).le_sqrt_var c m
    rw [F.ψ_eq] at this
    rw [← sq_sqrt (F.M t).var_nonneg]; nlinarith [sq_nonneg (√(F.M t).var * ‖x‖ - 1 / 4)]
  have b : ∫ z, ψ z * (1 / 4 / mass ψ) ≤ 𝔼 t, ∫ z, ψ z * x.meanOn ((F.M t).N z) := by
    rw [Fintype.expect_eq_sum_div_card, ← integral_finsetSum _ fun t _ => i t, ← integral_div]
    refine integral_mono (o.profile.integrable.mul_const _) ((integrable_finsetSum _ fun t _ => i t).div_const _) fun z => ?_
    by_cases e : ψ z = 0
    · simp [e]
    simp only [← Fintype.expect_eq_sum_div_card, ← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' pos).2 (F.pair_eq e m ▸ h z e)) (o.nonneg z)
  rw [integral_mul_const, ← mass, mul_div_cancel₀ _ pos.ne'] at b
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, ← Family.var] at a
  linarith

theorem tol_antitone {a b : ℕ} (p : 0 < a) (l : a ≤ b) : toleranceBound b ≤ toleranceBound a := by rw [toleranceBound, toleranceBound]; gcongr

variable [Linear Z] (S : Scene P) {n t C : ℕ} (M : Model S.G (Box S.D n)) (c : Comb)

theorem d2_marks (t z) : d2 (marks S M c.b t (S.round n z)) (bar c.b ((S.mark M (.lead (2 ^ t)) t).y z)) ≤ 2 / √t + toleranceBound c.b := by
  refine le_trans (le_of_eq (congrArg (fun y => d2 _ (bar c.b ((√t)⁻¹ • y))) (M.flag_congr fun x y => ?_))) (d2_mark_bar M c.b t _ (mod_cast c.b_pos))
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem bits_lead (t : ℕ) : (ReadingData.lead (2 ^ t)).bits = t := by
  rw [ReadingData.bits, ReadingData.cap_word]; push_cast; rw [log_pow, mul_div_cancel_right₀ _ (by positivity)]

variable [NeZero n] (big : 100 + 2 * S.D ≤ C) (lb : C ≤ c.b) (ln : c.b ≤ n) (lt : 2 / √t ≤ toleranceBound C)
include big lb ln lt

theorem le_coherence (e : n = C * t) (l : 16 ≤ t) (sized : ∀ z, c.profile z ≠ 0 → Sized n (S.form (S.round n z))) : (16 * C ^ 2 : ℝ)⁻¹ ≤ coherence S c t M := by
  have C0 : (100 : ℝ) ≤ C := by norm_cast; omega
  have t0 : 0 ≤ (√t)⁻¹ := by positivity
  have l' : (16 : ℝ) ≤ t := mod_cast l
  have norm : ‖(√t)⁻¹ • M.flag id‖ ≤ C := by
    rw [Flag.norm_smul _ t0, M.norm_flag, inv_mul_eq_div, ← sqrt_div (ent_nonneg _), sqrt_le_left C.cast_nonneg, div_le_iff₀ (by positivity), ent_id]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [logb_pow, logb_four_pow, e]
    exact_mod_cast by nlinarith [Nat.mul_le_mul_right (C * t) big]
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  refine ((fine c n (cellIn_round S n (constW_marks S M c.b t))).le_var (by rw [c.mass_profile]; linarith [c.b_pos])
    ((S.constW_flag M id).smul isLat_constW (√t)⁻¹) (by simp [mean_smul _ t0]) fun z ne => ?_).trans
      (mul_le_mul_of_nonneg_right (by gcongr; exact Flag.norm_nonneg _) (Family.var_nonneg _))
  set m := (S.mark M (.lead (2 ^ t)) t).y z
  have em : m = (√t)⁻¹ • M.flag ((ReadingData.lead (2 ^ t)).var (S.form (S.round n z))) := rfl
  have a : 1 / 2 ≤ pair m ((√t)⁻¹ • M.flag id) := by
    have f : (ReadingData.lead (2 ^ t)).Full n 4 := ReadingData.full_word ⟨le_rfl, by
      rw [e]; push_cast; rw [← rpow_natCast]; gcongr <;> nlinarith⟩
        (mul_le_of_le_one_right four_pos.le (rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (by positivity))))
    have k := f.le_ent (sized z ne)
    rw [sub_div, ← ReadingData.bits, bits_lead] at k
    rw [em, pair_smul_left _ _ t0, pair_smul_right _ _ t0, M.pair_flag_of_factors (Function.injective_id.factorsThrough _), ← mul_assoc, ← mul_inv,
      mul_self_sqrt t.cast_nonneg, le_inv_mul_iff₀ (by positivity)]
    linarith [Basics.div_log_le (four_pos (α := ℝ)).le]
  have b : d2 (bar c.b m) m ≤ toleranceBound c.b := (IsNormal.smul ⟨_, M.law_flag _⟩ _).d2_bar_le (by
    rw [Flag.norm_smul _ t0, M.norm_flag]
    exact inv_mul_le_one_of_le₀ (sqrt_le_sqrt ((ReadingData.ent_le ..).trans (bits_lead t).le)) (by positivity)) (by omega)
  have d := d2_fine c n (cellIn_round S n (constW_marks S M c.b t)) ln z
  rw [marks, clip_mark_eq_self] at d
  replace d := ((d2_triangle ..).trans (add_le_add d ((d2_triangle ..).trans (add_le_add (d2_marks S M c t z) b)))).trans
    (show _ ≤ 4 * toleranceBound C by linarith [tol_antitone (by omega) lb, tol_antitone (by omega) (lb.trans ln)])
  have k := (abs_le.1 ((abs_pair_sub_le ..).trans (mul_le_mul d norm (Flag.norm_nonneg _) (by rw [toleranceBound]; positivity)))).1
  have : 4 * toleranceBound C * C ≤ 1 / 4 := by rw [toleranceBound]; field_simp; grw [← C0]; norm_num
  rw [pair_comm]; linarith

theorem le_strength : coherence S c t M / 2 - 3 * toleranceBound C - 8 * c.b / n ≤ c.strength (S.mark M (.lead (2 ^ t)) t) := by
  have t0 := tolerance_pos₂ (b := C) (by omega)
  have t1 : toleranceBound C ≤ 1 / 12 := (tol_antitone two_pos (by omega)).trans (by norm_num [toleranceBound])
  have key := (coarse c _ (S.cellIn_mark M (.lead (2 ^ t)) t)).compare (fine c n (cellIn_round S n (constW_marks S M c.b t)))
    (by rw [c.mass_profile]; linarith [c.b_pos]) (stepwise_pieceOf c n) (fun t u z e => by simp only [fine, e]) (mass_piece c n) isLat_constW.zero mean_zero
    (fun _ _ => Marking.inW ..) (isLat_class _).zero (η := 2 * toleranceBound C) (η' := toleranceBound C) (ε := 4⁻¹) (e := 0) (by positivity) (by positivity)
    (fun z _ => ⟨_, constW_marks S M c.b t (S.round n z), fun s => (constW_marks _ _ _ _ _ s).2, ?_, ?_⟩) (by simp)
  · change 4⁻¹ * (_ * coherence S c t M - _ - _ - c.strength (S.mark M (.lead (2 ^ t)) t)) ≤ _ at key
    rw [c.mass_profile, Flag.norm_zero] at key
    have : 0 ≤ coherence S c t M := Family.var_nonneg _
    rw [div_eq_mul_inv _ (n : ℝ)]; nlinarith
  · refine le_trans ?_ ((d2_fine c n (cellIn_round S n (constW_marks S M c.b t)) ln z).trans (tol_antitone (by omega) (lb.trans ln)))
    rw [marks, clip_mark_eq_self]
  · rw [add_zero, add_zero, d2_comm]; exact (d2_marks S M c t z).trans (by linarith [tol_antitone (by omega) lb])

end Descent

open Descent in
theorem descends [Linear Z] (S : Scene P) (M : ∀ n, Model S.G (Box S.D n)) (E : Subfield ℝ) [NumberField E] {T : Setting Z} (hΛ : T.Λ = P.toLocal)
    (hf : T.f = S.f) (hs : T.strength = fun c k n => c.strength (S.mark (M n) k k.bits)) : Descends T E := by
  obtain ⟨K, stage⟩ := (stage S).exists
  obtain ⟨B, sweep⟩ := exists_sweep E
  obtain ⟨A, cross⟩ := S.exists_crosses
  obtain ⟨C, big, KC, BC⟩ : ∃ C, 100 + 2 * S.D ≤ C ∧ K ≤ C ∧ 2 * (B + 4) ≤ C := ⟨100 + 2 * S.D + K + 2 * B, by omega⟩
  have t0 := tolerance_pos₂ (b := C) (by omega)
  refine ⟨C, by omega, toleranceBound C, t0, fun c lb => ?_⟩
  obtain ⟨Q, bounded⟩ : ∃ Q, c.Bounded Q := by
    have e := eventually_ge_atTop (α := ℝ)
    have i {x : ℝ} (p : 0 < x) := tendsto_inv_atTop_zero.eventually_le_const p
    obtain ⟨Q, a, b, c, d, e⟩ := ((e _).and <| (e _).and <| (i c.ℓ_pos).and <| (eventually_all.2 fun j => (i (c.h_pos j)).and (e (c.h j))).and <|
      eventually_all.2 fun j => e (exp |c.ξ j|) : ∀ᶠ Q : ℝ in atTop, 2 * c.b + 2 ≤ Q ∧ c.J ≤ Q ∧ _).exists
    exact ⟨Q, a, b, c, d, e⟩
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have root := tendsto_sqrt_atTop.comp cast
  filter_upwards [eventually_ge_atTop (16 + c.b + K + A), (root.const_div_atTop 2).eventually_le_const t0, cast.eventually_ge_atTop Q,
    (cast.const_div_atTop (8 * c.b : ℝ)).eventually_le_const t0, cast.eventually_ge_atTop ((A + 1) * S.a * (2 * log Q)),
    root.eventually_ge_atTop (2 * (B + 4) * (2 * K + 2))] with t large lt Qt small low tall k n d first h sum
  have tpos : (16 : ℝ) ≤ t := by norm_cast; omega
  have grow (j) (l : j ≤ k) : 2 ^ j * (C * t) ≤ n j := by
    induction j with
    | zero => simp [first]
    | succ j ih => rw [pow_succ]; linarith [ih (by omega), (h j l).two_le]
  have Ct (j) (l : j ≤ k) : C * t ≤ n j := (Nat.le_mul_of_pos_left _ (by positivity)).trans (grow j l)
  have tn (j) (l : j ≤ k) : t ≤ n j := (Nat.le_mul_of_pos_left _ (by omega)).trans (Ct j l)
  have ρ0 (j) (l : j < k) : 0 ≤ (d j / t) ^ (1 / 4 : ℝ) := by have := (h j l).nonneg; positivity
  have step (j) (l : j < k) : Step S K c (n j) (n (j + 1)) t (n j / (B + 4)) (d j) := by
    obtain ⟨two, lg, d0, D, D0, lD, few⟩ := h j l
    have a := tn j l.le
    have b := Nat.mul_div_le (n j) (B + 4)
    have b' : (n j : ℝ) < (B + 4) * ((n j / (B + 4) : ℕ) + 1) := mod_cast Nat.lt_mul_div_succ _ (by omega)
    generalize n j / (B + 4) = U at *
    have n1 : (16 : ℝ) ≤ n (j + 1) := by norm_cast; omega
    have r0 := sqrt_nonneg (n j)
    have K0 := K.cast_nonneg (α := ℝ)
    have hU : t + (2 * K + 1) * √(n j) ≤ U := by
      have r := tall.trans (sqrt_le_sqrt (Nat.cast_le.2 a))
      have s : (2 * (B + 4) * t : ℝ) ≤ n j := mod_cast (Nat.mul_le_mul_right t BC).trans (Ct j l.le)
      have r1 : 1 ≤ √(n j) := one_le_sqrt.2 (by norm_cast; omega)
      refine le_of_mul_le_mul_left (a := (B + 4 : ℝ)) ?_ (by positivity)
      linarith [mul_le_mul_of_nonneg_right r r0, mul_self_sqrt (n j).cast_nonneg, mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ B + 4)]
    have rU : √(n j) ≤ U := by nlinarith
    obtain ⟨X, dense, silent⟩ := sweep U (by nlinarith) (n j) D (mod_cast by nlinarith) D0 (lD.trans rU)
    refine ⟨bounded.mono (Qt.trans (mod_cast a)), by omega, two, by nlinarith, ?_, ⟨d0, ?_⟩, X, dense, fun x m =>
      le_trans (Nat.cast_le.2 (ncard_le_ncard ?_ ((finite_le x).subset fun _ k => k.1)))
        (few x ⟨m.1, m.2.trans (pow_le_pow_right₀ (by linarith) KC)⟩)⟩
    · have l1 : 1 ≤ log (n (j + 1)) := (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_d9])
      rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
      grw [le_sqrt_of_sq_le ((pow_le_pow_right₀ l1 (by omega)).trans lg), ← hU]
      nlinarith [log_two_gt_d9, mul_nonneg K0 r0]
    · have := ((Finset.single_le_sum (fun j m => ρ0 j (Finset.mem_range.1 m)) (Finset.mem_range.2 l)).trans sum).trans (tolerance_le_half (by omega))
      refine le_trans (not_lt.1 fun k => ?_) (Nat.cast_le.2 (tn _ l))
      linarith [one_lt_rpow ((one_lt_div (by positivity)).2 k) (by norm_num : (0 : ℝ) < 1 / 4)]
    rintro q ⟨loud, lx⟩
    obtain ⟨g, m, no⟩ := T.mem_loud_iff_exists_not_silent.1 (hΛ ▸ hf ▸ loud)
    refine ⟨lx, g, m, fun ⟨m, ht, dn⟩ => no (silent _ ?_ g m (ht.trans rU) _ ?_)⟩
    · push_cast; rw [log_pow]; exact mul_le_of_le_one_right U.cast_nonneg (by linarith [log_two_lt_d9])
    obtain e | e := (Nat.succ_le_of_lt (den_pos (E.mul_mem (natCast_mem E D) m))).eq_or_lt
    · exact .inr ⟨den_dvd_iff.2 (by simpa using den_dvd_iff.1 e.symm.dvd), by linarith⟩
    · exact .inl (by linarith [log_le_log two_pos (show (2 : ℝ) ≤ den (D * g) from mod_cast e), log_two_gt_d9, exp_pos (-U)])
  have C0 : (100 : ℝ) ≤ C := by norm_cast; omega
  have key (j) (l : j ≤ k) : ∀ [NeZero (n j)] (M : Model S.G (Box S.D (n j))),
      (16 * C ^ 2 : ℝ)⁻¹ - K * ∑ i ∈ Finset.range j, ((d i / t) ^ (1 / 4 : ℝ) + c.b / n i) ≤ coherence S c t M := by
    induction j with
    | zero =>
      intro _ M
      have a := tn 0 l
      refine le_trans (by simp) (le_coherence S M c big lb (by omega) lt first (by omega) fun z ne => ?_)
      have p {k : ℕ} (l : k ≤ A + 1) : k * S.a * |Z.pos z| ≤ n 0 :=
        le_trans (by gcongr ?_ * _ * ?_; exacts [mod_cast l, bounded.abs_pos_le ne]) (low.trans (mod_cast a))
      have near := (S.isRounding (n 0)).near (by simpa using p (k := 1) (by simp))
      exact (cross _ (by omega) (θ := 1) (p (by simp)) (by simpa using p (by simp)) near (by simpa using near)).sized
    | succ j ih =>
      intro _ M
      have : NeZero (n j) := ⟨by have := tn j (by omega); omega⟩
      rw [Finset.sum_range_succ, mul_add, ← sub_sub]
      refine stage (step j l) _ ((sub_le_self _ (mul_nonneg K.cast_nonneg (Finset.sum_nonneg fun i m =>
        add_nonneg (ρ0 i (by grind)) (by positivity)))).trans (inv_le_one_of_one_le₀ (by nlinarith))) (ih (by omega)) M
  have a := tn k le_rfl
  have : NeZero (n k) := ⟨by omega⟩
  have geom : ∑ i ∈ Finset.range k, (c.b / n i : ℝ) ≤ toleranceBound C :=
    calc _ ≤ ∑ i ∈ Finset.range k, (c.b / t : ℝ) * (1 / 2) ^ i := Finset.sum_le_sum fun i m => by
          rw [one_div_pow, div_mul_div_comm, mul_one, mul_comm]
          gcongr; exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left t (by omega))).trans (grow i (by grind))
      _ ≤ c.b / t * 8 := by rw [← Finset.mul_sum]; gcongr; linarith [sum_geometric_two_le k]
      _ ≤ _ := le_of_eq_of_le (by ring) small
  simp only [hs, bits_lead]
  refine le_trans ?_ (le_strength S (M _) c big lb (by omega) lt)
  grw [← key k le_rfl, Finset.sum_add_distrib, sum, geom, KC, show 8 * (c.b : ℝ) / n k ≤ toleranceBound C from le_trans (by gcongr) small]
  have : 100 ^ 5 * (C : ℝ) ≤ C ^ 6 := by rw [pow_succ _ 5]; gcongr
  rw [toleranceBound]; field_simp; nlinarith

end FiniteCoverTheory.Generic
