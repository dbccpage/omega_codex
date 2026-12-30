import Gln.GaussianModel.FiniteCovers.IsolatedValues.Tests
import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingPairings
import Gln.GaussianModel.FiniteCovers.IsolatedValues.RepresentationMarks

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Entropy Probes Set Real MeasureTheory Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} {n : ℕ} {k : ReadingData} {u : Push} {U : ℝ}

theorem ReadingData.cap_nonneg' (k : ReadingData) : 0 ≤ k.cap := by unfold ReadingData.cap; positivity

theorem inv_sqrt_mul_le {x : ℝ} (l : x ≤ U) : (√U)⁻¹ * √x ≤ 1 := inv_mul_le_one_of_le₀ (sqrt_le_sqrt l) (sqrt_nonneg _)

namespace Scene
variable (S : Scene P) (M : Model S.G (Box S.D n)) (M' : Model S.G (Box S.D n × u.κ))

abbrev strength (M : ∀ n, Model S.G (Box S.D n)) (c : Comb) (k : ReadingData) (n : ℕ) : ℝ := c.strength (S.mark (M n) k k.bits)

theorem mark_isNormal (z) : IsNormal ((S.mark M k U).y z) := IsNormal.smul ⟨_, M.law_flag _⟩ _

theorem mark_norm_le (l : k.bits ≤ U) (z) : ‖(S.mark M k U).y z‖ ≤ 1 := by
  rw [mark, Flag.norm_smul _ (by positivity), M.norm_flag]; exact inv_sqrt_mul_le ((k.ent_le _).trans l)

theorem mark_eq_zero (e : k.cap = 0) : (S.mark M k U).y = 0 := funext fun z => Flag.norm_eq_zero.1 <| by
  rw [mark, Flag.norm_smul _ (by positivity), M.norm_flag, sqrt_eq_zero_of_nonpos ((k.ent_le _).trans (by simp [ReadingData.bits, e])), mul_zero]

theorem test_norm_le (l : u.bits ≤ U) (z) : ‖S.test M' U z‖ ≤ 1 := by
  rw [test, Flag.norm_smul _ (by positivity), M'.norm_neg, u.given_id]; exact inv_sqrt_mul_le l

theorem round_crosses : ∃ C : ℕ, ∀ ⦃C' n : ℕ⦄ ⦃z θ : Z⦄ ⦃X : ℝ⦄, C ≤ C' → C' ≤ n → C' * S.a * X ≤ n → |Z.pos z| ≤ 3 * X → |Z.pos (z * θ)| ≤ 3 * X →
    Crosses n (S.form (S.round n z)) (S.dir (S.round n (z * θ))) (S.f θ) := by
  obtain ⟨C, H⟩ := S.toCoef.exists_crosses
  refine ⟨3 * C + 3, fun C' n z θ X l k h a b => ?_⟩
  have key {x : ℝ} (a : |x| ≤ 3 * X) : C * S.a * |x| ≤ n ∧ S.a * |x| ≤ n := by
    have p : 0 ≤ X := by linarith [abs_nonneg x]
    have l : 3 * (C : ℝ) + 3 ≤ C' := by exact_mod_cast l
    have : (C + 1) * S.a * |x| ≤ n := calc _ ≤ (C + 1) * S.a * (3 * X) := by gcongr
      _ = (3 * C + 3) * S.a * X := by ring
      _ ≤ _ := le_trans (by gcongr) h
    constructor <;> nlinarith [show 0 ≤ S.a * |x| by positivity, show 0 ≤ C * S.a * |x| by positivity]
  exact H n (by omega) (key a).1 (key b).1 ((S.isRounding n).near (key a).2) ((S.isRounding n).near (key b).2)

theorem lemma71 : ∀ᶠ C in atTop, ∀ M, Lemma71 S.a (S.strength M) C := by
  obtain ⟨C₀, H⟩ := S.round_crosses
  filter_upwards [eventually_ge_atTop (C₀ + 100 + 13 * S.D)] with C large M c k n Q hb hn B pos cap full
  have U : 0 < k.bits := div_pos cap (by positivity)
  have s := sqrt_pos.2 U
  have key : 2 / 5 * √k.bits ≤ √(S.strength M c k n) * ‖(M n).flag id‖ := by
    refine Comb.le_sqrt_strength _ (S.constW_flag _ _) (by simp) fun z p => ?_
    have a : |Z.pos z| ≤ 3 * log Q := by linarith [B.abs_pos_le p, B.one_le_log]
    have sized := (H (θ := 1) (by omega) hn pos a (by simpa)).sized
    obtain ⟨y, -, -, -, law, j, sum, -⟩ := (M n).exists_part id (k.var (S.form (S.round n z)))
    have e := full.le_ent sized
    have mean : y.mean = 0 := IsNormal.mean ⟨_, law⟩
    have one := S.mark_norm_le (M n) (k := k) le_rfl z
    have near := (S.mark_isNormal (M n) z).d2_bar_le one (b := c.b) (by omega)
    rw [(M n).flag_congr (k := fun x => (id x, k.var (S.form (S.round n z)) x)) (k' := id) (by simp +contextual)] at sum
    rw [← sum]
    refine le_trans ?_ (le_pair_add_left ..)
    have zero : pair y (bar c.b ((S.mark (M n) k k.bits).y z)) = 0 := by
      simp [pair_bar, mean, mark, Flag.smul_apply _ (inv_pos.2 s), meanOn_of_joint (y := (M n).flag (k.var (S.form (S.round n z)))) (z := y)
        (by rw [joint_swap, j, Measure.prod_swap]) mean]
    have d := (neg_le_abs _).trans ((abs_pair_sub_le (bar c.b ((S.mark (M n) k k.bits).y z)) ((S.mark (M n) k k.bits).y z)
      ((M n).flag (k.var (S.form (S.round n z))))).trans (mul_le_mul (near.trans (tolerance_le_half c.two_le))
        (((M n).norm_flag _).trans_le (sqrt_le_sqrt (k.ent_le _))) (by simp) (by simp)))
    have own : 9 / 10 * √k.bits ≤ pair ((S.mark (M n) k k.bits).y z) ((M n).flag (k.var (S.form (S.round n z)))) := by
      rw [mark, pair_smul_left _ _ (inv_pos.2 s).le, pair_self, (M n).norm_flag, sq_sqrt (ent_nonneg _), le_inv_mul_iff₀' s, mul_assoc, mul_self_sqrt U.le,
        ReadingData.bits, ← mul_div_assoc]
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) e
      linarith [div_le_div_of_nonneg_left cap.le (by norm_num) (show (10 : ℝ) ≤ C by exact_mod_cast (by omega : 10 ≤ C))]
    rw [zero, Flag.pair_comm]; linarith
  have top : ent (id : Box S.D n → _) = 2 * n * S.D := by
    rw [ent_id]; simp [logb_pow, show logb 2 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow]; simp]; ring
  have sq := pow_le_pow_left₀ (by positivity) key 2
  rw [mul_pow, mul_pow, (M n).norm_flag, sq_sqrt U.le, sq_sqrt (Comb.strength_nonneg _), sq_sqrt (ent_nonneg _), top] at sq
  have e : k.cap ≤ k.bits := le_div_self cap.le (by positivity) (by linarith [log_two_lt_d9])
  have l : 13 * (S.D : ℝ) ≤ C := by exact_mod_cast (by omega : 13 * S.D ≤ C)
  have p : 0 ≤ S.strength M c k n * n := mul_nonneg (Comb.strength_nonneg _) n.cast_nonneg
  refine div_le_of_le_mul₀ (by positivity) (Comb.strength_nonneg _) ?_
  nlinarith [mul_le_mul_of_nonneg_left l p, mul_nonneg p S.D.cast_nonneg]

theorem lean_le : ∃ C : ℕ, ∀ ⦃c : Comb⦄ ⦃m : Fin c.J → Mark P⦄ ⦃t i Q R h E n k k' u κ e⦄ ⦃θ : Z⦄ (M : Model S.G (Box S.D n)),
    c.IsBoundedMarkedComb m t Q R h (c.ξ i + Z.pos θ) → 100 ≤ c.b → c.b ^ C ≤ 2 ^ n → C * S.a * Z.pos θ ≤ n → R * Q ^ C ≤ exp (Z.pos θ) → 0 ≤ c.ξ i →
    c.IsNegligiblePrimeSet E (Z.pos θ) → 0 < κ → k.cap ≤ κ → k.Tame n → k'.Tame n → Turns k k' u n (toleranceBound c.b * κ) (S.f θ) →
    (∀ M' : Model S.G (Box S.D n × u.κ), (∀ z, ‖S.test M' (κ / log 2) z‖ ^ 2 ≤ 1) →
      P.TruncatedHeightBoundPrice c.w (strip h (c.ξ i + Z.pos θ) c.ℓ) (c.b ^ 2) (1 / c.b ^ 2 + 2 * c.b ^ 2 * c.ℓ) (cellFlag _ _ (S.test M' (κ / log 2)))) →
    (∀ j, m j ≠ c.free → ∃ x, (x = k ∨ x = k') ∧ m j = S.mark M x (κ / log 2) ∧
      ∀ q ∈ deviatingPrimes P.toLocal S.f x (toleranceBound c.b * κ) (range u.u), |log q - (Z.pos θ + c.ξ i - c.ξ j)| ≤ c.ℓ → q ∈ E) →
    (c.marking m t).Passes c.w (c.tooth i) (strip h (c.ξ i + Z.pos θ) c.ℓ) θ (S.mark M k (κ / log 2)).y (S.mark M k' (κ / log 2)).y e →
    c.lean c.w (c.marking m t) i (S.mark M k (κ / log 2)) - c.lean c.w (c.marking m t) i (S.mark M k' (κ / log 2)) ≤ C / c.b + e := by
  obtain ⟨C₁, passed⟩ := Comb.passed S.rate
  obtain ⟨C₂, crosses⟩ := S.round_crosses
  refine ⟨C₁ + C₂ + 844, fun c m t i Q R h E n k k' u κ e θ M T hb level legs far ξ few p cap tame tame' turns price others passes => ?_⟩
  obtain ⟨M', rfl⟩ := M.exists_extend (Lens.fst (B := u.κ))
  have B := T.bounded
  have b := c.b_pos
  have one : 1 ≤ Q := by linarith [B.large]
  have pw {n} (l : n ≤ C₁ + C₂ + 844) : R * Q ^ n ≤ exp (Z.pos θ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one l) (by linarith [T.one_le])).trans far
  have high : log Q ≤ Z.pos θ := by
    simpa using log_le_log (by positivity) ((le_mul_of_one_le_left (by positivity) T.one_le).trans (pw (n := 1) (by omega)))
  have l64 : c.b ^ 64 ≤ 2 ^ n := (Nat.pow_le_pow_right (by omega) (by omega)).trans level
  have cap' : k'.cap ≤ κ := by linarith [turns.entropy, show 0 ≤ u.entropy from log_natCast_nonneg _]
  have bits {x : ℝ} (l : x ≤ κ) : x / log 2 ≤ κ / log 2 := by gcongr
  have norm := S.test_norm_le M' (bits (x := u.entropy) (by linarith [turns.entropy, k'.cap_nonneg']))
  have cross {z y : Z} {j} (a : Z.pos z ∈ c.interval j) (x : Z.pos (z * y) ∈ Ioo (c.ξ i + Z.pos θ) (c.ξ i + Z.pos θ + c.ℓ)) :=
    crosses (z := z) (θ := y) (by omega) ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left c.two_le _).trans level)) legs
      (by linarith [B.abs_pos_le (Comb.profile_ne a), B.one_le_log])
      (abs_le.2 ⟨by linarith [x.1, B.one_le_log], by linarith [x.2, B.one_le_log, (abs_le.1 (B.abs_le i)).2, c.ℓ_le_half]⟩)
  have three := passed (τ := S.test M' (κ / log 2)) T ((pw (by omega)).trans (by simpa)) (few.imp id (·.trans (by gcongr; simpa)))
    ((S.cellIn_test M' _).mono fun _ => And.right) (fun z => by simp [test, mean_smul]) norm (price M' fun z => pow_le_one₀ (by simp) (norm z))
    fun q g n y conj z j f a x s => by
      obtain ⟨r, o, e, loud⟩ := others j f
      rw [e]
      refine ReadingData.Silent.meanOn_le M' (cross a x) (by omega) l64 p (by rcases o with rfl | rfl <;> assumption)
        (by rcases o with rfl | rfl <;> assumption) (not_not.1 fun s => n (loud q ⟨g, y, conj, s⟩ ?_)) turns.small s
      obtain ⟨y, rfl⟩ := isConj_iff.1 conj
      simp only [Z.pos_mul, Z.pos_inv, P.pos_cls] at x
      exact abs_le.2 ⟨by linarith [x.1, a.2], by linarith [x.2, a.1]⟩
  have four := passes (S.test M' (κ / log 2)) (280 / c.b ^ 2) (S.cellIn_test M' _) (by positivity) (.of_forall fun z a =>
    have a := Comb.mem_of_tooth a
    turns.d2_le M' (cross a (by rw [Z.pos_mul]; exact ⟨by linarith [a.1], by linarith [a.2]⟩)) (by omega) l64 p cap tame cap' tame')
  have a {x : ReadingData} (l : x.cap ≤ κ) := abs_le.1 (Comb.abs_lean_sub_le (m := m) (t := t) (i := i) (S.mark_isNormal (M'.restrict .fst))
    (S.mark_norm_le _ (k := x) (bits l)) hb)
  have w : c.w * (280 / c.b ^ 2 : ℝ) ≤ 840 / c.b := (mul_le_mul_of_nonneg_right c.w_le (by positivity)).trans_eq (by field_simp; norm_num)
  push_cast at four w ⊢
  linear_combination three + four + (a cap).2 + (a cap').1 + w + (by positivity : (0 : ℝ) ≤ C₂ / c.b)

end Scene
end FiniteCoverTheory.Isolation
