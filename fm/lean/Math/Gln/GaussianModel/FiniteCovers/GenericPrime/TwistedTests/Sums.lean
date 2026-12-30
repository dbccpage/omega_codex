import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.CommonPart
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Sums

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Real Cost Cost.Tests

variable {a E E₀ W q m : ℕ} {X β κ : Type} {ζ : ℂ} {g : GaussianInt} {K Q : ℝ} {d₀ d : Fin W → Unit → Coord a → ℤ}
  [NeZero E] [NeZero E₀] [NeZero W] [Fintype X] [Nonempty X]

theorem ent_linkWord (p : 0 < m) : ent (linkWord Q m : Core X a W E E₀ → _) ≤ Fintype.card (Coord a) * logb 2 W + logb 2 m := by
  have := NeZero.of_pos p; have := NeZero.pos W
  refine (ent_le_card _).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod (Vec a W), Fintype.card_fun, ZMod.card, ZMod.card, Nat.cast_mul, logb_mul (by positivity) (by positivity),
    Nat.cast_pow, logb_pow]

theorem forgets_twinGoal (p : 0 < m) (hi : X → κ) : given id (twinGoal (E := E) (E₀ := E₀) d₀ d m hi) ≤ logb 2 (W / m + 1) + given id hi := by
  have x : given (fun s : Core X a W E E₀ => s.1.2) (twinGoal d₀ d m hi) ≤ given id hi :=
    le_trans (by exact given_mono (fun _ _ _ e => e) fun _ _ e => congr($e.2.2.2)) ((Lens.trans .fst .snd : Lens (Core X a W E E₀) X).uniform.given_eq id hi).le
  have u : given (fun s : Core X a W E E₀ => s.1.1.1.1 / m) (twinGoal d₀ d m hi) ≤ logb 2 (W / m + 1) :=
    given_le_of_choices (le_add_of_nonneg_left (by positivity)) fun _ => ⟨.Iic (W / m), by simpa using Nat.cast_div_le,
      fun s _ => Finset.mem_Iic.2 (Nat.div_le_div_right s.1.1.1.2.le)⟩
  refine (((Near.of_given u).and (.of_given x)).and (.refl _)).given_le ?_ |>.trans_eq (add_zero _)
  rintro ⟨⟨⟨u, _⟩, _⟩, _⟩ ⟨⟨⟨u', _⟩, _⟩, _⟩ ⟨⟨e, x⟩, f⟩
  obtain rfl : u = u' := Fin.ext (Nat.ext_div_mod e congr($f.2.2.1))
  simp_all [twinGoal, topGoal, goal]

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C}

theorem neg_add_box (M : Model G (Core X a W E E₀)) (k : Fin W × Reg a E₀ → κ) (k' : Reg a E × X → β) :
    (M.restrict (.prod (.trans .fst .fst) .id)).neg k + (M.restrict (.trans .fst (.prod .snd .id))).neg k' =
      M.neg fun s => (k (s.1.1.1, s.2), k' (s.1.1.2, s.1.2)) := by
  have := Cost.Tests.neg_add_neg M ⟨fun s => ((s.1.1.1, s.2), s.1.1.2, s.1.2), fun s => (((s.1.1, s.2.1), s.2.2), s.1.2), fun _ => rfl, fun _ => rfl⟩ k k'
  simp only [Equiv.coe_fn_mk] at this
  rw [← this, M.neg_restrict, M.neg_restrict]
  refine congrArg₂ _ (M.neg_congr ?_) (M.neg_congr ?_) <;> rintro ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ <;> simp [Lens.rest_eq_iff, and_comm]

theorem IsShiftPair.d2_le (h : IsShiftPair ζ K E E₀ d₀ d) {k : Reg a E → β} (box : IsBox W (ζ⁻¹ * g) k) (size : Mild a (g / Q) K) (norm : Complex.normSq g = q)
    (one : 1 ≤ Q) (pow : (Q ^ 2) ^ a = m) (le : m ≤ W) (hi : X → κ) (M : Model G (Core X a W E E₀)) :
    d2 ((M.restrict (.prod (.trans .fst .fst) .id)).neg (goal d₀) + (M.restrict (.trans .fst (.prod .snd .id))).neg (fun s => (k s.1, hi s.2)) +
      M.flag (linkWord Q m)) (M.neg (twinGoal d₀ d (q ^ a) hi)) ≤ 7 * √(9 * cr a (K ^ 2)) := by
  have K0 := h.mild.ge; have c0 := cr_nonneg_of_nonneg (a := a) (sq_nonneg K); have Wp := h.pos
  have mp : 0 < m := by exact_mod_cast (pow ▸ by positivity : (0 : ℝ) < m)
  have qp : 0 < q := by exact_mod_cast norm ▸ Complex.normSq_pos.2 (div_ne_zero_iff.1 size.ne).1
  let v (s : Core X a W E E₀) := (goal d₀ (s.1.1.1, s.2), k s.1.1.2, hi s.1.2)
  have count : ent (linkWord Q m : Core X a W E E₀ → _) + ent v - ent (twinGoal (E := E) (E₀ := E₀) d₀ d (q ^ a) hi) ≤ 3 * cr a (K ^ 2) := by
    have l := ent_linkWord (X := X) (a := a) (W := W) (E := E) (E₀ := E₀) (Q := Q) mp
    have b := (abs_le.1 box.forgets).1
    have e : ent v ≤ logb 2 (Nat.card (Reg a E₀)) + (ent k + ent hi) := (ent_pair_le ..).trans (add_le_add (ent_le_card _) ((ent_pair_le ..).trans
      (add_le_add (((Lens.fst.trans .fst).trans .snd).uniform.ent_eq k).le ((Lens.fst.trans .snd).uniform.ent_eq hi).le)))
    have f := forgets_twinGoal (E := E) (E₀ := E₀) (d₀ := d₀) (d := d) (pow_pos qp a) hi
    have r : (m : ℝ) / (q ^ a : ℕ) ≤ K / 50 := le_of_eq_of_le (by
      rw [inv_div, map_div₀, Complex.normSq_ofReal, ← _root_.sq, div_pow, pow, norm, Nat.cast_pow]) ((normSq_pow_le _).trans size.inv)
    have r : logb 2 (m * (W / (q ^ a : ℕ) + 1)) ≤ logb 2 (W * (2 * K ^ 2 + 2)) := logb_le_logb_of_le one_lt_two (by positivity) (by
      grw [mul_add_one, mul_div_left_comm, r, le, ← mul_add_one]; gcongr <;> linarith [h.sq])
    rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity)] at r
    have c : logb 2 (2 * K ^ 2 + 2) ≤ cr a (K ^ 2) :=
      cr_eq_card_mul_logb .. ▸ le_mul_of_one_le_left (logb_nonneg one_lt_two (by linarith [h.sq])) (by exact_mod_cast Fintype.card_pos)
    have c' : cr a 100 ≤ cr a (K ^ 2) := by rw [cr_eq_card_mul_logb, cr_eq_card_mul_logb]; gcongr; simp; exact h.sq.1
    rw [given_id, given_id, Fintype.card_prod _ (Reg a E₀), Fintype.card_prod _ X, Fintype.card_prod, Fintype.card_fin] at f
    simp only [Nat.card_eq_fintype_card, Nat.cast_mul] at e f
    rw [logb_mul, logb_mul, logb_mul] at f <;> try positivity
    linarith [given_id k]
  have join := h.le_join box size norm one pow hi
  have mod : Modular (linkWord Q m) v (fun _ => ()) (twinGoal d₀ d (q ^ a) hi) (9 * cr a (K ^ 2)) := by
    refine ⟨((given_eq_zero ..).2 fun _ _ _ => rfl).trans_le (by positivity), ((given_eq_zero ..).2 fun _ _ _ => rfl).trans_le (by positivity),
      join.trans (by linarith), ?_, by rw [ent_const]; linarith⟩
    rw [given_swap]; linarith [ent_pair_le (linkWord Q m) v]
  have := M.d2_flag_add_neg mod
  rw [M.flag_const, zero_add, add_comm] at this
  rwa [neg_add_box]

end FiniteCoverTheory.Generic.Tests
