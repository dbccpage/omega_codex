import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.RegisterVectorDecomposition
import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.TruncatedMarks

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag Isolation Entropy Matrix Real
open Set hiding pair_comm
open scoped BigOperators
variable {D n n' t U : ℕ} {x : ℝ}

structure Sizes (D n' n t U : ℕ) (x : ℝ) : Prop where
  two_le : 2 * n' ≤ n
  short : 4 * U ≤ n'
  large : 100 * (D + 1) * (n + 3) ^ 2 ≤ x
  le : 2 ^ t * x ^ 15 ≤ 2 ^ U

namespace Sizes
variable (h : Sizes D n' n t U x)
include h

theorem ge : 100 * (D + n + 1) ≤ x := le_trans (mod_cast by nlinarith [Nat.zero_le (D * n), Nat.zero_le (D * n ^ 2)]) h.large

theorem big : 100 ≤ x := le_trans (mod_cast by omega) h.ge

theorem one_le : 1 ≤ x := by linarith [h.big]

theorem pow_le {k : ℕ} (l : k ≤ 15) : x ^ k ≤ 2 ^ U :=
  (pow_le_pow_right₀ h.one_le l).trans ((le_mul_of_one_le_left (by have := h.big; positivity) (one_le_pow₀ one_le_two)).trans h.le)

theorem x_le : x ≤ 2 ^ U := by simpa using h.pow_le (k := 1)

theorem U_pos : 1 ≤ U := Nat.pos_of_ne_zero fun e => by have := h.big.trans h.x_le; norm_num [e] at this

theorem pow_U : ((2 : ℝ) ^ U) ^ 4 ≤ 2 ^ n' := by rw [← pow_mul']; exact pow_le_pow_right₀ one_le_two h.short

theorem U_le : (2 : ℝ) ^ U ≤ 2 ^ n' := pow_le_pow_right₀ one_le_two (by linarith [h.short])

theorem ratio : Ratio (x ^ 7)⁻¹ n' n :=
  have := h.big
  ⟨by linarith [h.two_le, h.short, h.U_pos], h.two_le, inv_anti₀ (by positivity) ((h.pow_le (by simp)).trans h.U_le), by grw [← this]; norm_num⟩

theorem bits : logb 2 (Fintype.card (OverlappingRegisters D n' n)) ≤ x := by
  rw [show Fintype.card (OverlappingRegisters D n' n) = 2 ^ (2 * (n' * D + n * D * (n + 1))) by simp [pow_mul, pow_add], Nat.cast_pow, logb_pow]
  refine le_trans ?_ h.large
  simp only [Nat.cast_ofNat, logb_self_eq_one one_lt_two, mul_one]
  exact_mod_cast by nlinarith [Nat.mul_le_mul_right D h.two_le, Nat.zero_le (D * n), Nat.zero_le (D * n ^ 2)]

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} (M : Model G (OverlappingRegisters D n' n)) {α : Type*}

theorem norm_neg (k : _ → α) : ‖M.neg k‖ ≤ x := by
  rw [M.norm_neg, given_id, sqrt_le_left (by linarith [h.big])]; nlinarith [h.bits, h.big, ent_nonneg k]

theorem norm_flag (k : _ → α) : ‖M.flag k‖ ≤ x := by
  rw [M.norm_flag, sqrt_le_left (by linarith [h.big])]; nlinarith [h.bits, h.big, given_id k, given_nonneg id k]

theorem exists_test {i : Fin D} {v : Fin D → ℝ} (m : v i ∈ Icc 2⁻¹ (2 ^ (n' / 8 : ℝ))) (near : ∀ j ≠ i, |v j| ≤ (x ^ 7)⁻¹ ^ 2 * v i) {S : Set ℝ}
    (sweep : ∀ N, IsRangeCovering S n' N) : ∃ s d, ∀ (b : ℕ) (c : Fin D → ℝ) (g η : ℝ), Sized n' c → |c ⬝ᵥ v - g| ≤ (2 ^ (4 * n))⁻¹ →
      (ReadingData.lead (2 ^ U)).Silent η S g → -(√(2 * η) + 2 * x⁻¹) ≤ pair (M.neg (slide i s d)) (mark M b t fun ω => ↑(c ⬝ᵥ (whole (x ^ 7)⁻¹ ω).vec)) := by
  obtain ⟨q, q1, e1, -, e4, e8, -⟩ := Basics.exists_root n'
  have big := h.big
  have uq : 2 ^ U ≤ q ^ 2 := le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (h.pow_U.trans_eq (by rw [e8]; ring))
  have v0 : 0 < v i := by linarith [m.1]
  obtain ⟨s, d, k⟩ := h.ratio.exists_slide v0 near (S := S) fun X p => by
    obtain ⟨N, l⟩ := pow_unbounded_of_one_lt (X / v i) one_lt_two
    obtain ⟨u, mem, k⟩ := sweep N (X / v i) ⟨by positivity, l.le.trans (by gcongr <;> simp)⟩
    refine ⟨u, mem, ?_⟩
    rw [show X - u * v i = -((u - X / v i) * v i) by field_simp; ring, abs_neg, abs_mul, abs_of_pos v0, le_inv_mul_iff₀ (by positivity)]
    grw [k, m.2, h.pow_le (by simp), uq, e1, e4, e8, ← pow_succ, ← pow_add]; exact pow_le_pow_right₀ q1 (by simp)
  choose u mem small k using k
  refine ⟨s, d, fun b c g η sized cross silent => le_trans ?_ (le_pair_neg M b (ε := (x ^ 3)⁻¹) (δ := 3 * (2 ^ U)⁻¹) (r := (x ^ 3)⁻¹ ^ 2) _
    (fun ω => (ReadingData.lead (2 ^ U)).shift (u ω * g)) (fun w a => ↑(c ⬝ᵥ (w.1.vec + sumUp (x ^ 7)⁻¹ w.2)) + ZMod.toAddCircle (a ())) (h.ratio.prob_rare_le.trans ?_)
      (fun ω ok => ?_) (by positivity) (by positivity) ?_)⟩
  · have a : ent (fun ω => (ReadingData.lead (2 ^ U)).shift (u ω * g)) ≤ 2 * η := by
      have f := toFinite ((fun u => (ReadingData.lead (2 ^ U)).shift (u * g)) '' S)
      refine (ent_le_of_mem (s := f.toFinset) fun ω => f.mem_toFinset.2 ⟨_, mem ω, rfl⟩).trans (le_trans ?_ (Basics.div_log_le silent.sharp.nonneg))
      rw [logb, ← ncard_eq_toFinset_card _ f]
      gcongr
      exact (log_le_iff_le_exp (mod_cast (ncard_pos f).2 ⟨_, _, mem 0, rfl⟩)).2 silent.few
    have η0 := silent.sharp.nonneg
    have b : 3 * (x ^ 3)⁻¹ + (x ^ 3)⁻¹ ^ 2 * x ≤ x⁻¹ ^ 2 := by field_simp; nlinarith
    have c : 10 * (x ^ 3)⁻¹ * x ≤ x⁻¹ := by field_simp; linarith
    have d : √(2 * η + x⁻¹ ^ 2) ≤ √(2 * η) + x⁻¹ := by
      rw [sqrt_le_left (by positivity), add_sq, sq_sqrt (by positivity)]; gcongr; exact le_add_of_nonneg_right (by positivity)
    grw [a, h.bits, h.norm_neg, sqrt_sq (by positivity), b, c, d]; linarith
  · calc _ = 18 * D * (n * (n + 3)) / x ^ 7 := by ring
      _ ≤ x / x ^ 7 := by gcongr; exact le_trans (by rw [sq]; gcongr <;> linarith) h.large
      _ = _ := by field_simp
  · have a : |c ⬝ᵥ ((whole (x ^ 7)⁻¹ ω).vec - ((slide i s d ω).1.vec + sumUp (x ^ 7)⁻¹ (slide i s d ω).2 + u ω • v))| ≤ (2 ^ U)⁻¹ := by
      refine (Basics.abs_dot_le sized.le (k ω ok)).trans ?_
      have := h.ge.trans (h.x_le.trans uq)
      grw [show (D : ℝ) ≤ q ^ 2 by linarith [D.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)],
        show (n + 4 : ℝ) ≤ q ^ 2 by linarith [D.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)], e1, e8, uq]
      field_simp; exact q1
    have b : |u ω * (c ⬝ᵥ v - g)| ≤ (2 ^ U)⁻¹ := by
      have l : |u ω| ≤ 2 ^ n * 2 ^ n * 2 ^ n := by
        have a := small ω
        have b := h.ge.trans (h.x_le.trans (pow_le_pow_right₀ one_le_two (by linarith [h.short, h.two_le] : U ≤ n)))
        rw [abs_mul, abs_of_pos v0] at a
        calc _ ≤ 2 * (n + 2) * (2 : ℝ) ^ n := by nlinarith [m.1, abs_nonneg (u ω)]
          _ ≤ _ := by gcongr ?_ * ?_ * _ <;> linarith [D.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]
      grw [abs_mul, l, cross, h.U_le, ← h.ratio.inv_le, pow_mul']; exact le_of_eq (by field_simp)
    have r : |u ω * g - _root_.round (2 ^ U * (u ω * g)) / 2 ^ U| ≤ (2 ^ U)⁻¹ := by
      rw [sub_div' (by positivity), abs_div, abs_pow, abs_two, ← one_div, mul_comm]; gcongr; linarith [abs_sub_round (2 ^ U * (u ω * g))]
    change dist _ (_ + ZMod.toAddCircle ((_root_.round ((2 ^ U : ℕ) * (u ω * g)) : ℤ) : ZMod (2 ^ U))) ≤ _
    rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add]
    refine (dist_coe_le _ _ 0).trans ?_
    rw [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at a
    push_cast; rw [abs_le] at a b r ⊢; constructor <;> linarith
  · grw [← h.le]; field_simp; grw [← big]; norm_num

theorem d2_add (b : ℕ) {c c' : Fin D → ℝ} (s : Sized n' c) (s' : Sized n' c') (near : ∀ j, |c j - c' j| ≤ (2 ^ n')⁻¹ ^ 2) :
    d2 (mark M b t (fun ω => ↑(c ⬝ᵥ (whole (x ^ 7)⁻¹ ω).vec)) + (√t)⁻¹ • M.flag Prod.snd)
      (mark (M.restrict .fst) b t (fun ω => ↑(c' ⬝ᵥ ω.vec)) + (√t)⁻¹ • M.flag Prod.snd) ≤ 20 * (x ^ 3)⁻¹ := by
  classical
  obtain ⟨q, q1, e1, -, -, e8, -⟩ := Basics.exists_root n'
  have big := h.big
  have uq : 2 ^ U ≤ q ^ 2 := le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (h.pow_U.trans_eq (by rw [e8]; ring))
  have dq : 18 * (D : ℝ) ≤ q ^ 2 := by linarith [h.ge.trans (h.x_le.trans uq), D.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]
  have key : 18 * D * (q * (2 ^ n')⁻¹) ≤ ((2 : ℝ) ^ U)⁻¹ := by grw [dq, e8, uq]; field_simp; exact one_le_pow₀ q1
  have key' := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) q1) (by positivity)).trans key
  have u0 : 0 < ((2 : ℝ) ^ U)⁻¹ := by positivity
  refine d2_mark_add b M (g := fun ω => c ⬝ᵥ (upper (x ^ 7)⁻¹ ω).vec) (nearPhase_of_sized s' h.U_pos h.short) ?_ (by positivity) ?_
  · refine (Finset.expect_le_expect (g := fun ω => 2 * (2 ^ U)⁻¹ + if Edge (2 * (2 ^ n')⁻¹) (upper (x ^ 7)⁻¹ ω.2) then 1 else 0) fun ω _ => ?_).trans ?_
    · split_ifs with e
      · rw [← AddCircle.coe_add]; exact ((dist_coe_le _ _ _).trans (abs_sub_round _)).trans (by linarith)
      have a : |c ⬝ᵥ ((whole (x ^ 7)⁻¹ ω).vec - ((upper (x ^ 7)⁻¹ ω.2).vec + ω.1.vec))| ≤ _ := Basics.abs_dot_le s.le fun j =>
        (vec_move e (y := ω.1.vec) (i := j) (by
          grw [abs_of_nonneg (vec_nonneg ..), vec_le, ← pow_le_pow_right₀ (one_le_two (α := ℝ)) h.two_le, pow_mul']; exact le_of_eq (by field_simp))).trans h.ratio.inv_le
      have b : |(c - c') ⬝ᵥ ω.1.vec| ≤ D * (2 ^ n')⁻¹ :=
        (Basics.abs_dot_le near fun j => (abs_of_nonneg (vec_nonneg ..)).trans_le (vec_le ω.1 j)).trans_eq (by field_simp)
      rw [← AddCircle.coe_add]
      refine (dist_coe_le _ _ 0).trans ?_
      simp only [dotProduct_sub, dotProduct_add, sub_dotProduct, e1, abs_le, Int.cast_zero] at a b ⊢
      constructor <;> linarith
    · have : pr (fun ω : OverlappingRegisters D n' n => Edge (2 * (2 ^ n')⁻¹) (upper (x ^ 7)⁻¹ ω.2)) ≤ _ :=
        ((upperLens (x ^ 7)⁻¹).uniform.prob_comp_eq _).trans_le (prob_edge_le (h.ratio.inv_le.trans (le_mul_of_one_le_left (by positivity) one_le_two)))
      rw [Finset.expect_add_distrib, Fintype.expect_const, ← prob_eq_expect₂]; linarith
  · grw [← h.le]; field_simp; grw [← big]; norm_num

end Sizes
end FiniteCoverTheory.Generic.Descent
