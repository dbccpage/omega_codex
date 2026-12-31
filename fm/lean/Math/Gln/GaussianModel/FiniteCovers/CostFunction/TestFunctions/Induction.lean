import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.BaseCase
import Gln.GaussianModel.FiniteCovers.CostFunction.WordLengthInduction

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (G : Gauss P.c.C) [Fact (G.sites ⊆ P.sitesᶜ)] (T : Target P) (a : ℕ)

theorem exists_isBox : ∀ᶠ x : ℝ in atTop, ∀ (N) {E Q t : ℕ} {R y W ε : ℝ} [NeZero E] (g : Grid T a E Q R y) {I X α : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Nonempty X] {hi : X → α} {v : Z → _} {r : Z → _}, (∀ z ∈ T.zone R, IsError (E := E) Q (DigitLevelRegister.vec (I := I) (a := a) (E := E)) (T.χ z) (v z) (r z)) →
    (∀ p ∈ T.primes x, p ≤ Real.exp R) → T.reach * Real.log x ≤ R → y ≤ x → ε ∈ Ioc 0 (1 / 2) → x⁻¹ ≤ ε ^ 100 → 0 < t → W = 2 ^ t → W ≤ E →
    given id hi ≤ carry I (Coord a) Q → 16 * Real.logb 2 (Q + 2) ≤ (ε ^ 100) ^ 2 * t → 400 * Q ^ 3 / √E ≤ (x⁻¹ ^ 1000) ^ 2 → ∀ M : Model G (DigitLevelRegister I a E × X),
      let d := √(Fintype.card (Coord a))
      ∃ Y : T.B.BandFlag, IsBox N (fun z s => box (g.A z) W E s.vec) (fun p z => r z (p.1 ^ (2 * a))) hi M (unit I t) x (d * x⁻¹) (d * ε⁻¹ ^ 100) (d * ε) Y := by
  filter_upwards [exists_box G T a, eventually_ge_atTop √(Fintype.card (Coord a))] with x h dx N E Q t R y W ε _ g I X α _ _ _ _ _ hi v r er pr xR yx e xe tp w WE l c
    rare M d
  have dp : 0 < d := by positivity
  have xp : 0 < x := dp.trans_le dx
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast tp
  have ν1 : (1 : ℝ) ≤ Fintype.card I * (Fintype.card (Coord a) * t) := by exact_mod_cast Nat.succ_le_of_lt (by positivity)
  obtain ⟨Y, ch, sz, near, im⟩ := h g hi M (ν := Fintype.card I * (Fintype.card (Coord a) * t)) xR yx e xe ⟨w ▸ one_le_pow₀ one_le_two, WE⟩ (by positivity)
    (by rw [w, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]) l
    (by unfold carry; linarith [mul_le_mul_of_nonneg_left c (by positivity : (0 : ℝ) ≤ Fintype.card I * Fintype.card (Coord a))])
  refine ⟨d • Y, (uses_box im).smul d, ch.smul dp.le, sz.smul dp.le, ?_, (leaks_box im (by positivity) fun p m z n y k ⟨π, e⟩ => ?_).smul dp.le, fun k e η p l => ?_⟩
  · have : unit I t = d * (√(Fintype.card I * (Fintype.card (Coord a) * t)))⁻¹ := by
      rw [mul_left_comm, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_inv_cancel_left₀ dp.ne', unit]
    have e (y : L.SubspaceFlag) : unit I t • y = d • (√(Fintype.card I * (Fintype.card (Coord a) * t)))⁻¹ • y := by rw [this, GaussianFoundations.Flag.smul_smul _ dp.le (by positivity)]
    simp only [cellwiseNegFlag, e]
    rw [cells, T.B.fibred.cellFlag_smul (cellIn_neg M _ (g.fine.1.comp fun A s => (box A W E s.1.vec, hi s.2))), d2_smul _ _ dp.le]
    exact mul_le_mul_of_nonneg_left near dp.le
  · have : given (fun s : DigitLevelRegister I a E × X => r z (p.1 ^ (2 * a)) s.1) (fun s => (box (g.A y) W E s.1.vec, hi s.2)) ≤ _ :=
      le_trans (by exact given_mono (fun _ _ _ e => e) fun _ _ => congrArg Prod.fst) (((uniform_fst (Ω' := X)).given_eq _ _).trans_le
        (g.given_le (er z (g.mem n)) (g.mem n) k (pr p m) e (k := fun s => box (g.A y) W E s.vec) fun _ _ e i =>
          (inBox_of_eq (ω := DigitLevelRegister.vec) DigitLevelRegister.norm_le (g.rounds y k) (w ▸ one_le_pow₀ one_le_two) (by linarith [g.big]) e i).near))
    have p : 0 ≤ x⁻¹ ^ 1000 := by positivity
    generalize x⁻¹ ^ 1000 = η at *
    rw [inv_mul_le_iff₀ (by positivity), ← le_div_iff₀' two_pos]
    refine Real.sqrt_le_iff.2 ⟨by positivity, this.trans ?_⟩
    grw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← rare, ← t1]; exact le_of_eq (by ring)
  · have := forgets_box (k := fun z (s : DigitLevelRegister I a E) => box (g.A z) W E s.vec) im ⟨by positivity, inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ν1)⟩ k e η p l
    grw [moves_smul _ _ dp.le, this, show d ≤ x from dx]; exact le_of_eq (by ring)

theorem exists_exponent (d : ℝ) (K : ℕ) : ∃ A : ℕ, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), ∀ n t : ℕ, 3 ≤ n → δ⁻¹ ^ A * Real.log n ≤ t →
    ∃ θ ∈ Ioc (0 : ℝ) (1 / 2), 10 * (d * θ) ≤ δ ∧ K * Real.logb 2 n ≤ (θ ^ 100) ^ 2 * t := by
  obtain ⟨j, h⟩ := pow_unbounded_of_one_lt (max (10 * d) (2 * K)) one_lt_two
  rw [max_lt_iff] at h
  refine ⟨(j + 1) * 100 * 2 + j, fun δ m n t n3 l => ?_⟩
  have p := m.1
  have u : 2 ^ j ≤ δ⁻¹ ^ j := by grw [← two_le_inv m]
  refine ⟨δ ^ (j + 1), ⟨by positivity, (pow_le_of_le_one p.le (by linarith [m.2]) (by simp)).trans m.2⟩, ?_, ?_⟩
  · grw [← mul_assoc, h.1, u, pow_succ, inv_pow, inv_mul_cancel_left₀ (by positivity)]
  · have := Real.log_natCast_nonneg n
    grw [← l, ← pow_mul, ← pow_mul, ← mul_assoc (j + 1), pow_add δ⁻¹, mul_assoc (δ⁻¹ ^ _), inv_pow, mul_inv_cancel_left₀ (by positivity), ← u, ← h.2, Real.logb,
      ← (by linarith [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2)]
    exact le_of_eq (by ring)

variable [P.HasInfinity]

set_option maxHeartbeats 800000 in
theorem HasLadder.step (K₀ : ℕ) : ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), ∀ {t n₀ : ℕ} {c ε : ℝ}, HasLadder G T a t n₀ c ε → 8 * t ≤ n₀ → 2 * n₀ ≤ n →
    δ⁻¹ ^ A * Real.log n ≤ t → c ≤ n ^ 2 → ∀ η > 0, ∀ (N) [NeZero N] {U I X α : Type} [Fintype U] [Nonempty U] [Fintype I] [Nonempty I] [DecidableEq I] [Fintype X]
    [Nonempty X] {u : U → I → ℕ} (hi : X → α), (∀ s i, u s i < 2 ^ (2 * t)) → Real.logb 2 (Fintype.card U) ≤ Fintype.card I * (2 * t : ℕ) →
    given id hi ≤ K₀ * Real.logb 2 n → ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (l : Lens Ω ((U × DigitLevelRegister I a (2 ^ n)) × X)), ∀ M : Model G Ω, ∃ Y : T.B.BandFlag,
      Ladder N u M (l.trans .fst) (unit I (2 * t)) (c + δ) (n ^ 2) (ε + δ) η Y ∧ KnowsErrors N M Y (l.get · |>.1.2) DigitLevelRegister.vec (3 / (2 ^ n : ℕ)) η ∧
        Forgets (M.restrict (l.trans (.prod .snd .id))) hi Y (((n : ℝ) ^ 60) ^ 4) := by
  let d := √(Fintype.card (Coord a))
  have D1 : (1 : ℝ) ≤ Fintype.card (Coord a) := by exact_mod_cast Fintype.card_pos
  have d1 : 1 ≤ d := Real.one_le_sqrt.2 D1
  obtain ⟨K, K1, K2⟩ : ∃ K, 60 * T.reach * (2 * a) * 2 + 1 ≤ K ∧ K₀ ≤ K := ⟨_, le_max_left .., le_max_right ..⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 16 * K + 60 * T.reach + 200000 := ⟨_, rfl⟩
  obtain ⟨A, ex⟩ := exists_exponent d J
  obtain ⟨C, rounds⟩ := exists_rounds T a 1
  have lim (k : ℕ) [NeZero k] : Tendsto (fun n : ℕ => (n : ℝ) ^ k) atTop atTop := (tendsto_pow_atTop (NeZero.ne k)).comp tendsto_natCast_atTop_atTop
  use A
  filter_upwards [(lim 3).eventually (Tests.step G T), (lim 60).eventually ((exists_isBox G T a).and (T.eventually_scale.and T.eventually_primes)),
    eventually_ge_atTop (C + 6 * Fintype.card (Coord a) + 400)] with n step ⟨boxes, sc, pr⟩ big δ m t n₀ c ε lower tn nn l cn η ηp N _ U I X α _ _ _ _ _ _ _ u hi lt card few
  obtain ⟨θ, θm, θδ, l⟩ := ex δ m n t (by omega) l
  have θp := θm.1
  have bigR : (C + 6 * Fintype.card (Coord a) + 400 : ℝ) ≤ n := by exact_mod_cast big
  have n4 : (400 : ℝ) ≤ n := by exact_mod_cast (by omega : 400 ≤ n)
  have n1 : (1 : ℝ) ≤ n := by linarith
  have tn' : 16 * (t : ℝ) ≤ n := by exact_mod_cast (by omega : 16 * t ≤ n)
  have dn : d ≤ n := Real.sqrt_le_iff.2 ⟨by simp, by nlinarith [C.cast_nonneg (α := ℝ)]⟩
  have lg : 1 ≤ Real.logb 2 n := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by simp; omega)
  have θ1 : θ ^ 100 ≤ θ := pow_le_of_le_one θp.le (by linarith [θm.2]) (by simp)
  have l (k : ℕ) (h : k ≤ J) : k * Real.logb 2 n ≤ (θ ^ 100) ^ 2 * t := by grw [h, l]
  have l' (k : ℕ) (h : k ≤ J) : k * Real.logb 2 n ≤ t := by grw [l k h, θ1, θm.2]; linarith [t.cast_nonneg (α := ℝ)]
  have pow (k : ℕ) (h : k ≤ J) : (n : ℝ) ^ k ≤ 2 ^ t := by
    rw [← Real.logb_le_logb one_lt_two (by positivity) (by positivity)]; simpa [Real.logb_pow] using l' k h
  have tp : 0 < t := by have := l' 1 (by omega); exact_mod_cast (by push_cast at this; linarith : (0 : ℝ) < t)
  have θn : d * θ⁻¹ ^ 100 ≤ n := by
    have := l 1 (by omega); have p := pow_pos θp 100
    rw [inv_pow, mul_inv_le_iff₀ p]; generalize θ ^ 100 = y at *
    refine le_of_mul_le_mul_right ?_ p; push_cast at this; nlinarith [m.2, sq_nonneg y]
  have θn' : θ⁻¹ ^ 100 ≤ n := (le_mul_of_one_le_left (by positivity) d1).trans θn
  rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity)] at θn'
  have eR : Real.exp (T.reach * Real.log (n ^ 60)) = (n ^ 60) ^ T.reach := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have ln : Real.log n = Real.log 2 * Real.logb 2 n := by rw [Real.logb]; field_simp
  have QW : 4 * (n ^ K) ^ 2 ≤ 2 ^ t := (Nat.cast_le (α := ℝ)).1 (by push_cast; grw [← pow (K * 2 + 1) (by omega), pow_succ' _ (K * 2), pow_mul]; gcongr; linarith)
  have two {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have sq : (2 ^ t) ^ 2 = 2 ^ (2 * t) := by ring
  have Rn : T.reach * Real.log (n ^ 60) ≤ n := by
    have := l' (60 * T.reach) (by omega)
    grw [Real.log_pow, ln, (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)]; push_cast at this ⊢; linarith
  obtain ⟨B, fine, rounds⟩ := rounds n (by omega)
  have n2 := mul_le_mul_of_nonneg_left n4 n.cast_nonneg
  have n3 := mul_le_mul_of_nonneg_left n2 n.cast_nonneg
  have g : Grid T a (2 ^ n) (n ^ K) (T.reach * Real.log (n ^ 60)) (n ^ 3) := ⟨B, fine.mono Rn (by grw [(by omega : C ≤ n)]; linarith),
    fun z h => by simpa using rounds z ⟨h.1, h.2.trans Rn⟩, by grw [Real.log_pow, ln, ← lg, ← T.le_reach]; push_cast; linarith [Real.log_two_gt_d9],
    by push_cast; grw [eR, ← pow_le_pow_right₀ n1 K1, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ']; gcongr ?_ * ?_; linarith; exact le_of_eq (by ring),
    le_trans (by grw [← Nat.le_self_pow two_ne_zero]) (QW.trans (two (by omega)))⟩
  obtain ⟨v, r, fv, fr, er⟩ := g.exists_errors I
  obtain ⟨sh, fs, shift⟩ := (exists_shift T a).choose_spec n (by omega) fun s i => (lt s i).trans_le (two (by omega))
  have lQ : 16 * Real.logb 2 ((n ^ K : ℕ) + 2) ≤ (θ ^ 100) ^ 2 * (2 * t : ℕ) := by
    grw [← (by omega : t ≤ 2 * t), ← l (16 * (K + 1)) (by omega), Nat.cast_mul, mul_assoc, ← Real.logb_pow]
    push_cast; gcongr; simp; rw [pow_succ]; nlinarith [one_le_pow₀ n1 (n := K)]
  have few : given id hi ≤ carry I (Coord a) (n ^ K : ℕ) := by
    have : given id hi ≤ Real.logb 2 ((n ^ K : ℕ) + 2) := by grw [few, K2, ← Real.logb_pow]; gcongr <;> simp
    have p := given_nonneg id hi
    grw [carry, ← this, ← D1, ← (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card I)]; simp
  obtain ⟨Ω, _, _, l₀, lower⟩ := lower N (halves_lt (W := 2 ^ t) (by positivity) (sq ▸ lt)) (card.trans_eq (by simp; ring))
  rw [show unit (I × Bool) t = unit I (2 * t) by simp [unit, mul_assoc]] at lower
  have nn' : (n₀ : ℝ) ^ 2 ≤ (n / 2) ^ 2 := by gcongr; rw [le_div_iff₀' two_pos]; exact_mod_cast nn
  obtain ⟨Ω, _, _, l, h⟩ := step (n ^ 60) (by rw [← pow_mul]; exact pow_le_pow_right₀ n1 (by simp)) sc η ηp (N := N) (W := 2 ^ t) (m := n) (ε := d * θ) (hi := hi)
    (c := c) (s := n₀ ^ 2) (δ := ε) (l₀ := l₀) g fs.1 shift fv fr er (eR ▸ pr) (sq ▸ lt) (sq ▸ two (by omega)) (sq ▸ two (by omega)) QW (by linarith) (by linarith)
    (unit_nonneg (I := I) (2 * t)) (unit_mul_le (by positivity) (by
      grw [θ1] at lQ
      have := mul_le_mul_of_nonneg_left lQ (by positivity : (0 : ℝ) ≤ Fintype.card I * Fintype.card (Coord a))
      rw [mul_pow, Real.sq_sqrt (by positivity)]; unfold carry at *; linarith [given_nonneg id hi]))
    (unit_mul_le (by simp) (by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, sq]; simp only [Nat.cast_pow, Real.logb_pow, Nat.cast_two, Real.logb_self_eq_one one_lt_two, mul_one]
      rw [mul_comm _ ((2 * t : ℕ) : ℝ)]; gcongr; linarith [C.cast_nonneg (α := ℝ)]))
    (unit_mul_le (by simp) (by
      rw [logb_card_rung_eq, Fintype.card_prod I]; simp only [Nat.cast_pow, Real.logb_pow, Nat.cast_two, Real.logb_self_eq_one one_lt_two, mul_one]
      calc _ = Fintype.card I * (1 * ((6 * Fintype.card (Coord a) : ℕ) * n₀) : ℝ) := by simp only [Fintype.card_bool, Nat.cast_mul]; ring
        _ ≤ _ := by rw [pow_two]; gcongr; exacts [by exact_mod_cast (by omega : 1 ≤ 2 * t), by omega, by omega]))
    (fun M => (lower M).imp fun _ h => h.mono le_rfl le_rfl le_rfl (by rw [inv_pow, ← pow_mul]; exact inv_anti₀ (by positivity) (pow _ (by omega))))
    fun M => by
      obtain ⟨Y, h⟩ := boxes N (t := 2 * t) (W := (2 ^ t : ℕ) ^ 2) g er (eR ▸ pr) le_rfl (pow_le_pow_right₀ n1 (by simp)) θm
        ((inv_anti₀ (by positivity) (le_self_pow₀ n1 (by simp))).trans θn') (by omega) (by exact_mod_cast sq) (by exact_mod_cast sq.trans_le (two (j := n) (by omega))) few lQ (by
          have : (n : ℝ) ^ (1 + K * 3 + 60 * 1000 * 2) ≤ √(2 ^ n : ℕ) := (pow _ (by omega)).trans (Real.le_sqrt_of_sq_le (by exact_mod_cast sq.trans_le (two (j := n) (by omega))))
          rw [pow_add, pow_add, pow_one, pow_mul, pow_mul, pow_mul] at this
          rw [inv_pow, inv_pow]
          have p : 0 < (((n : ℝ) ^ 60) ^ 1000) ^ 2 := by positivity
          generalize (((n : ℝ) ^ 60) ^ 1000) ^ 2 = y at *
          grw [← this, n4]; push_cast; exact le_of_eq (by field_simp)) M
      have : d * ((n : ℝ) ^ 60)⁻¹ ≤ ((n : ℝ) ^ 3)⁻¹ ^ 18 := by grw [dn.trans (le_self_pow₀ n1 (by simp : 6 ≠ 0))]; exact le_of_eq (by field_simp)
      exact ⟨Y, h.uses, h.boxFlagCondition.mono this, h.size.mono θn, h.near, h.leaks.mono this, h.forgets⟩
  refine ⟨Ω, ‹_›, ‹_›, l, fun M => (h M).imp fun Y h => ⟨h.1.mono ?_ (by linarith) (by linarith) le_rfl, h.2⟩⟩
  linarith [inv_anti₀ (by positivity) (le_self_pow₀ n1 (by simp : 3 ≠ 0)), le_mul_of_one_le_left θp.le d1]

theorem climbs : ∃ A, Climbs (HasLadder G T a) 8 A := by
  classical
  obtain ⟨A, step⟩ := HasLadder.step G T a 0
  refine ⟨A, by simp, fun h a b N _ U I _ _ _ _ u lt card => ?_, (base G T a).mono fun t h δ m _ => h δ m.1.le, ?_⟩
  · obtain ⟨Ω, _, _, l, h⟩ := h N lt card
    exact ⟨Ω, ‹_›, ‹_›, l, fun M => (h M).imp fun _ h => h.mono a le_rfl b le_rfl⟩
  filter_upwards [eventually_forall_ge_atTop.2 step] with t step δ m n tn l c cm ε _ h N _ U I _ _ _ _ u lt card
  obtain ⟨Ω, _, _, l, h⟩ := step n (by omega) δ m h le_rfl (by omega) l cm.2 (2 ^ (2 * t))⁻¹ (by positivity) N (id : Unit → Unit) lt card (by simp)
  exact ⟨Ω, ‹_›, ‹_›, _, fun M => (h M).imp fun _ h => h.1⟩

end FiniteCoverTheory.Cost.Tests
