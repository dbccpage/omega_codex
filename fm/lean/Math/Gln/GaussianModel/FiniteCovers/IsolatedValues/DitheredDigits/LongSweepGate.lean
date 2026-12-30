import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.SweepTests

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations Entropy Set Blocks Real

variable {n D r₁ r₂ t : ℕ} {B : Blocks n} {ι : Type} [Fintype ι] {s : ι → ℝ} {i : Fin D} {v : Fin D → ℝ} {u : ℤ → ℝ} {a p : ℝ}

variable (t s) in
theorem exists_add : ∃ (add : (Push.long t s).κ → (Push.long t s).κ → (Push.long t s).κ) (carry : _ → _ → ι → Prop) (rest : _ → _ → ℝ),
    (∀ x y z, add x z = add y z → x = y) ∧ ∀ y z, (Push.long t s).u (add y z) = rest y (carry y z) + (Push.long t s).u z := by
  classical
  refine ⟨fun y z : ι → Fin (2 ^ t) => y + z, fun (y z : ι → Fin (2 ^ t)) l => 2 ^ t ≤ (y l).1 + z l,
    fun (y : ι → Fin (2 ^ t)) c => ∑ l, ((y l).1 - if c l then 2 ^ t else 0) * s l, fun _ _ _ => add_right_cancel (G := ι → Fin (2 ^ t)),
    fun (y z : ι → Fin (2 ^ t)) => (Finset.sum_congr rfl fun l _ => ?_).trans Finset.sum_add_distrib⟩
  simp only [Pi.add_apply, Fin.val_add_eq_ite]; split_ifs with k
  · rw [Nat.cast_sub k]; push_cast; ring
  · push_cast; ring

theorem abs_round_add (a b : ℝ) : |((round (a + b) - round a - round b : ℤ) : ℝ)| ≤ 3 / 2 := by
  have x := abs_le.1 (abs_sub_round (a + b)); have y := abs_le.1 (abs_sub_round a); have z := abs_le.1 (abs_sub_round b)
  rw [abs_le]; push_cast; constructor <;> linarith

theorem given_move_add {Ω W : Type} [Fintype Ω] (ω : Ω → Box D n) (r u : Ω → ℝ) (v : Fin D → ℝ) (w : Ω → W) :
    given (fun x => (ω x).move ((r x + u x) • v)) w ≤ given (fun x => (ω x).move (u x • v)) w + given r w + 2 * D := by
  obtain ⟨e, le, he⟩ : ∃ e : Ω → Fin D → ℤ, (∀ j x, |(e x j : ℝ)| ≤ 3 / 2) ∧
      ∀ x j, (ω x).move ((r x + u x) • v) j = ((ω x).move (u x • v)).move (r x • v) j + e x j :=
    ⟨_, fun j x => abs_round_add (2 ^ n * (r x * v j)) (2 ^ n * (u x * v j)), fun x j => by
      simp only [Box.move, Pi.smul_apply, smul_eq_mul, add_mul, mul_add, Int.cast_sub]; abel⟩
  have small : ent e ≤ 2 * D := (ent_pi_le e).trans <| (Finset.sum_le_card_nsmul _ _ 2 fun j _ => (ent_le_of_abs_le (by norm_num) (le j)).trans (by
    rw [show (2 * (3 / 2) + 1 : ℝ) = 2 ^ 2 by norm_num, logb_pow]; simp)).trans (by simp [mul_comm])
  have : given (fun x => (ω x).move ((r x + u x) • v)) w ≤ given (fun x => (((ω x).move (u x • v), r x), e x)) w :=
    given_mono (fun x y _ h => funext fun j => by simp only [Prod.mk.injEq] at h; rw [he, he, h.1.1, h.1.2, h.2]) fun _ _ => id
  linarith only [this, small, given_pair_le (fun x => ((ω x).move (u x • v), r x)) e w, given_pair_le (fun x => (ω x).move (u x • v)) r w, given_le_ent e w]

theorem exists_perm (mem : ∀ a, u a ∈ range (Push.long t s).u) (p0 : 0 ≤ p)
    (h : Decodes (slide B r₁ r₂ i u v).var Prod.fst (fun x => u ((slide B r₁ r₂ i u v).ζ r₁ x)) v a p) :
    ∃ γ : Equiv.Perm (B.State D × (Push.long t s).κ), (∀ x, (γ x).1.1 = x.1.1) ∧
      given (fun x => ((Push.long t s).var v ((γ x).1.1, (γ x).2), (γ x).1.2)) (fun x => ((slide B r₁ r₂ i u v).var x.1, x.2)) ≤
        a + 3 * p + p ^ 2 * (D * (2 * n)) + (Fintype.card ι + 2 * D) := by
  generalize slide B r₁ r₂ i u v = σ at h ⊢
  choose list hu using fun x : B.State D => mem (σ.ζ r₁ x)
  obtain ⟨add, carry, rest, cancel, split⟩ := exists_add t s
  let F (x : B.State D × (Push.long t s).κ) : B.State D × (Push.long t s).κ := ((x.1.1, fun a => σ.member (.inl a) x.1), add x.2 (list x.1))
  have inj : Function.Injective F := fun x y e => by
    simp only [F, Prod.mk.injEq] at e
    have : x.1 = y.1 := σ.eq_of_member e.1.1 fun a => eq_of_modEq 0 ((ZMod.intCast_eq_intCast_iff ..).1 (congrFun e.1.2 a))
      (by rw [add_zero]; exact σ.adapted.mem (.inl a) _) (by rw [add_zero]; exact σ.adapted.mem (.inl a) _)
    exact Prod.ext this (cancel _ _ _ (this ▸ e.2))
  refine ⟨.ofBijective F (Finite.injective_iff_bijective.1 inj), fun _ => rfl, ?_⟩
  have move := ((uniform_fst (Ω' := (Push.long t s).κ)).given_eq (fun x : B.State D => x.1.move (u (σ.ζ r₁ x) • v)) σ.var).trans_le (h.given_move p0)
  have few : ent (fun x : B.State D × (Push.long t s).κ => carry x.2 (list x.1)) ≤ Fintype.card ι :=
    (ent_le_card _).trans (by rw [Nat.card_fun]; simp [logb_pow])
  rw [← add_assoc]
  refine le_trans ?_ ((given_move_add (fun x : B.State D × (Push.long t s).κ => x.1.1) (fun x => rest x.2 (carry x.2 (list x.1))) (fun x => u (σ.ζ r₁ x.1)) v
    fun x => (σ.var x.1, x.2)).trans (add_le_add_left (add_le_add (le_trans ?_ move) (le_trans ?_ few)) _))
  · refine given_mono (fun x y a b => ?_) fun _ _ => id
    have offs (l) : σ.member (.inl l) x.1 = σ.member (.inl l) y.1 := part_eq.1 (Prod.mk.inj a).1 (.inl l) (by simp)
    simp only [Equiv.ofBijective_apply, F, offs, Push.var, split, hu, b]
  · exact given_mono (fun _ _ _ => id) fun _ _ k => (Prod.mk.inj k).1
  · exact given_le_of_carry _ fun x y a b => congrArg₂ rest (Prod.mk.inj a).2 b

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C}

theorem l2Dist_gate_le {X O κ α β : Type} [Fintype X] [Fintype O] [Fintype κ] (M : Model G ((X × O) × κ)) (γ : Equiv.Perm ((X × O) × κ)) {w : X × O → α}
    {w' : X × κ → β} (h : given (fun x => (w' ((γ x).1.1, (γ x).2), (γ x).1.2)) (fun x => (w x.1, x.2)) ≤ a) :
    Flag.d2 ((M.restrict .fst).neg w) (M.gate γ.symm • (M.restrict (.prod .fst .id)).neg w') ≤ √(2 * (2 * a + given id w' - given id w)) := by
  have e : (M.restrict .fst).neg w = M.neg fun x => (w x.1, x.2) := (M.neg_restrict ..).trans (M.neg_congr (by simp))
  have e' : M.gate γ.symm • (M.restrict (.prod .fst .id)).neg w' = M.neg fun x => (w' ((γ x).1.1, (γ x).2), (γ x).1.2) := by
    rw [M.neg_restrict, M.gate_smul_neg]
    refine M.neg_congr fun x y => ?_
    have : Nonempty X := ⟨x.1.1⟩
    have : Nonempty κ := ⟨x.2⟩
    simp [funext_iff, Lens.rest]
  have x := congrArg (‖·‖ ^ 2) e
  have y := congrArg (‖·‖ ^ 2) e'
  simp only [Motives.Aut.norm_smul, Model.norm_neg, sq_sqrt (given_nonneg _ _)] at x y
  rw [e, e', M.d2_neg, x, y, given_id, given_id]
  exact (M.d2_flag_le_gap ..).trans (sqrt_le_sqrt (by rw [gap, given_swap]; linarith))

end FiniteCoverTheory.Isolation.Dither
