import Gln.GaussianModel.FiniteCovers.Entropy.LeadingDigits.Offset

noncomputable section
namespace FiniteCoverTheory.Entropy.Offset
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function Rules Filter ProbabilityTheory MeasureTheory
open scoped BigOperators

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω : Type} {α : Type*} {r : Reg} {M : Model G Ω} {P : Model G (Ω × ZMod r.1)}

theorem gaussian_mono {φ} (Y : IsYoung φ) {a b : NNReal} (l : a ≤ b) :
    ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 a ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 b := by
  obtain rfl | n := eq_or_ne b 0
  · rw [nonpos_iff_eq_zero.1 l]
  have m := Y.continuous.measurable
  have g : gaussianReal 0 a = (gaussianReal 0 b).map (√(a / b) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [n, div_pow]
  have c : √(a / b) ≤ 1 := Real.sqrt_le_one.2 (div_le_one_of_le₀ l b.2)
  rw [g, lintegral_map (by fun_prop) (by fun_prop)]; gcongr with t
  have := Y.convex.2 (Set.mem_univ t) (Set.mem_univ 0) (Real.sqrt_nonneg _) (sub_nonneg.2 c) (add_sub_cancel ..)
  simp only [Y.zero, smul_eq_mul, mul_zero, add_zero] at this
  exact this.trans (mul_le_of_le_one_left (Y.nonneg t) c)

structure Fresh (M : Model G Ω) (P : Model G (Ω × ZMod r.1)) : Prop where
  fst : P.restrict .fst = M
  snd : P.restrict .snd = spare G r
  within : ∃ T, M.Within T ∧ Disjoint T {r}

theorem eventually_fresh (M : Model G Ω) : ∀ᶠ n in atTop, ∃ P, Fresh (r := reg n) M P := by
  obtain ⟨T, w⟩ := M.exists_within
  filter_upwards [avoids T] with n a
  have D : Disjoint T {reg n} := by simpa
  obtain ⟨P, a, b⟩ := w.exists_prod (N := spare G _) ⟨depends_dial _, acts_dial _⟩ D
  exact ⟨P, a, b, T, w, D⟩

def digit (B : ℕ) (r : Reg) (x : Ω → UnitAddCircle) (p : Ω × ZMod r.1) := Digit.lead B (x p.1 + ZMod.toAddCircle p.2)

theorem given_digit_le [Fintype Ω] (B) [NeZero B] (x : Ω → UnitAddCircle) : given (digit B r x) Prod.snd ≤ Real.logb 2 B := by
  grw [given_le_ent, ent_le_card, Nat.card_zmod]

namespace Fresh
variable (h : Fresh M P) (B : ℕ) (x : Ω → UnitAddCircle) (k : Ω → α)
include h

theorem nearest : Nearest C (G.sitesOf ({r} : Finset Reg)) (P.flag Prod.snd) (P.flag fun p => (digit B r x p, p.2))
    (cut G B r fun s => x (M.lens.get s)) := by
  have g s : P.lens.get s = (M.lens.get s, (dial r).get s) := Prod.ext congr(($h.fst).lens.get s) congr(($h.snd).lens.get s)
  rw [show P.flag Prod.snd = reading G (part {r}) from reading_congr_of_iff G (by simp [g, dial_iff]),
    show P.flag _ = seen G {r} fun s => Digit.lead B (x (M.lens.get s) + offset r s) from reading_congr_of_iff G (by simp [g, dial_iff, digit, offset])]
  apply Offset.nearest

theorem flag_eq : M.flag k = P.flag fun p => k p.1 := h.fst ▸ rfl

theorem off_flag : (M.flag k).In (Off C (G.sitesOf ({r} : Finset Reg))) := let ⟨_, w, D⟩ := h.within; reading_in_off_of_disjoint G (depends_map w.get k) D

theorem off_total (t) : (M.total t).In (Off C (G.sitesOf ({r} : Finset Reg))) :=
  let ⟨_, w, D⟩ := h.within; fun u => ⟨M.const_total t u, On.compl (M.sited_total w.get w.set t u) (apart G D.symm)⟩

theorem flag_add : M.flag k + P.flag Prod.snd = P.flag fun p => (k p.1, p.2) := by
  have := M.fintype; rw [h.flag_eq]; exact P.flag_add_of_info (info_fst_snd k id)

theorem mean_cut : (cut G B r fun s => x (M.lens.get s)).mean = 0 := by simpa using (h.nearest B x).mean_eq.symm

theorem le_pair {w : L.SubspaceFlag} (m : w.In (Off C (G.sitesOf ({r} : Finset Reg)))) :
    pair (P.flag fun p => (digit B r x p, p.2)) w ≤ pair (cut G B r fun s => x (M.lens.get s)) w := by
  have n := h.nearest B x
  simpa [(factors_off C _).pair_add_left n.off n.on m] using n.le_pair m

theorem parallel : M.Parallel (cut G B r fun s => x (M.lens.get s)) := by
  have n := h.nearest B x
  generalize cut G B r _ = c at n
  have H := factors_off C (G.sitesOf ({r} : Finset Reg))
  have o := (spare G r).sited_total (depends_dial r) (acts_dial r)
  have F : P.flag Prod.snd = (spare G r).total 1 := by rw [← h.snd, Model.total_one]; rfl
  have up : M.total 1 + (spare G r).total 1 = P.total 1 := by rw [← F, M.total_one, h.flag_add, P.total_one]; rfl
  have down : M.total (-1) + (spare G r).total (-1) = P.total (-1) := by
    rw [← M.neg_const (), ← (spare G r).neg_const (), ← h.fst, ← h.snd, P.neg_restrict, P.neg_restrict, P.neg_congr (k' := Prod.snd) (by simp), add_comm,
      P.neg_congr (k' := Prod.fst) (by simp), Model.neg, Model.neg, (P.parallel_flag _).add_total (P.parallel_flag _), F,
      show P.flag Prod.fst = _ from (M.total_one.trans (h.flag_eq id)).symm, up, ← P.total_add, add_neg_cancel_left]
  have m := off_add n.off (h.off_total 1)
  have e := n.eq (off_add m (h.off_total (-1))) <| (n.le (off_add m (h.off_total _))).antisymm' <| by
    rw [show c + M.total 1 + M.total (-1) + P.flag Prod.snd = c + P.flag Prod.snd + P.total 1 + P.total (-1) by
      rw [← up, ← down, F, H.add_add_add_comm n.off (o 1) (h.off_total 1) (o 1), ← Model.total_add,
        H.add_add_add_comm m (o _) (h.off_total _) (o _), ← Model.total_add, add_neg_cancel_right]]
    have := (P.parallel_flag fun p => (digit B r x p, p.2)).along
    conv_lhs => rw [← this.cancel 1, line_one, line_neg_one]
    exact (d2_add_le ..).trans (d2_add_le ..)
  have a := congr(‖$e‖ ^ 2); have b := le_pair_add_right (M.total (-1)) (c + M.total 1) (M.total (-1))
  have d := le_pair_add_right c (M.total 1) (M.total (-1))
  have := M.fintype
  rw [Flag.norm_add_sq, Flag.norm_add_sq] at a; rw [← e] at b; rw [M.total_opposite] at d
  simp only [← pair_self, M.pair_total, pair_comm (M.total (-1)), pair_zero_right] at a b d
  unfold Model.Parallel; linarith

theorem norm_cut [NeZero B] : ‖cut G B r fun s => x (M.lens.get s)‖ ≤ √(Real.logb 2 B) := by
  have n := h.nearest B x; have := M.fintype
  grw [← given_digit_le (r := r) B x, ← P.d2_flag_pair_right, d2_comm]
  simpa using n.d2_le (.self n.on (factors_off ..).left.zero)

theorem cost_youngFunctional_cut_le_gaussian [NeZero B] {φ} (Y : IsYoung φ) :
    cost φ (cut G B r fun s => x (M.lens.get s)) 0 ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 (Real.logb 2 B).toNNReal := by
  have := M.fintype
  obtain ⟨y, -, -, -, l, -, e, -⟩ := P.exists_part (digit B r x) Prod.snd
  grw [(h.nearest B x).cost_youngFunctional_nearest_le Y, ← gaussian_mono Y (Real.toNNReal_mono (given_digit_le (r := r) B x)), ← l, ← cost_differenceMean_zero _ Y.continuous.measurable,
    ← Y.cost_differenceMean_add_le y 0 (P.flag Prod.snd), e, zero_add]

theorem cut_near : d2 (cut G B r fun s => x (M.lens.get s)) (M.flag fun ω => Digit.lead B (x ω)) ≤ 2 := by
  have n := h.nearest B x; have := M.fintype
  have c := (ent_le_of_mem fun p : Ω × ZMod r.1 => SlidingFunctions.Projection.carry_mem B (x p.1) (ZMod.toAddCircle p.2)).trans
    (Real.logb_le_logb_of_le (y := 2) one_lt_two (by simp) (mod_cast Finset.card_le_two))
  grw [n.d2_le (.self n.on (h.off_flag _)), h.flag_add, P.d2_flag_le_gap, (gap_le_of_carry _ fun p q e => ?_).trans (mul_le_mul_of_nonneg_left c zero_le_two)]
  · simp
  simp only [Prod.mk.injEq, digit]; exact and_congr_left fun i => by rw [i] at e ⊢; grind

variable {x k} in
theorem le_pair_cut [Fintype Ω] {b : ℝ} (f : x.FactorsThrough k) (l : ∀ a, b ≤ ent fun ω => Digit.lead B (x ω + a)) :
    3 / 4 * b ≤ pair (cut G B r fun s => x (M.lens.get s)) (M.flag k) := by
  have n := h.nearest B x; have := M.nonempty
  generalize cut G B r _ = c at n
  have b : b ≤ given (digit B r x) Prod.snd := by
    rw [given_congr (k' := digit B r x) (c' := Lens.fst.rest) (by simp) (by simp), Lens.given_rest]
    exact Finset.le_expect Finset.univ_nonempty fun p _ => l (ZMod.toAddCircle p.2)
  have F : (fun p => (digit B r x p, p.2)).FactorsThrough fun p => (k p.1, p.2) := fun p q e => by simp only [digit, f (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  have g := n.growth (h.off_flag k)
  rw [h.flag_add, P.d2_flag_of_factors F, Real.sq_sqrt (given_nonneg ..), given_of_factors F, ent_pair, ent_pair, d2_sq c, M.norm_flag_sq] at g
  have t := pow_le_pow_left₀ (d2_nonneg ..) (d2_triangle (P.flag fun p => (digit B r x p, p.2)) (P.flag Prod.snd + c) (P.flag Prod.snd)) 2
  rw [d2_comm, P.d2_flag_pair_right, Real.sq_sqrt (given_nonneg ..), d2_add_self, add_comm _ c] at t
  linarith [sq_nonneg (d2 (P.flag fun p => (digit B r x p, p.2)) (c + P.flag Prod.snd) - ‖c‖),
    (given_le_ent _ Prod.snd).trans_eq ((uniform_fst (Ω' := ZMod r.1)).ent_eq k)]

end Fresh
end FiniteCoverTheory.Entropy.Offset
