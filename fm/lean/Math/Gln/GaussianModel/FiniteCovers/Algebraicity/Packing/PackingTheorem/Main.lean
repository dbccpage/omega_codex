import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.RegularSplitting

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag Filter Real Finset Topology
universe v

namespace Tower
variable {E L : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [Lattice L] [BoundedOrder L] [RankLattice L] [CompleteSpace L]

inductive Weighs (T : Tower E L) (W : Set ℝ) : ℕ → ℝ → (Flag E → Flag L) → Prop
  | zero : Weighs T W 0 0 fun _ => 0
  | succ {n s f w} : Weighs T W n s f → w = 0 ∨ w ∈ W → Weighs T W (n + 1) (s + w ^ 2) fun y => f y + (w • y).map (T.copy n)

variable {T : Tower E L} {W : Set ℝ} {n m : ℕ} {s : ℝ} {f : Flag E → Flag L}

theorem Weighs.mono (h : T.Weighs W n s f) (l : n ≤ m) : T.Weighs W m s f := by
  induction l with
  | refl => exact h
  | step _ ih => simpa using ih.succ (.inl rfl)

theorem Weighs.holds (h : T.Weighs W n s f) {y} (b : Bdd y) : T.Holds (f y) := by
  induction h with
  | zero => exact T.holds_zero
  | succ _ _ ih => exact ih.add (T.holds_copy (b.smul _) _)

theorem Weighs.exists (h : T.Weighs W n s f) : ∃ w : ℕ → ℝ, (∀ j, w j = 0 ∨ w j ∈ W) ∧
    ∀ w' : ℕ → ℝ, (∀ j < n, w' j = w j) → ∑ j ∈ range n, w' j ^ 2 = s ∧ ∀ y, T.stack w' y n = f y := by
  induction h with
  | zero => exact ⟨0, by simp, by simp [stack]⟩
  | @succ n _ _ t _ m ih =>
    obtain ⟨w, a, b⟩ := ih
    refine ⟨Function.update w n t, by grind, fun w' e => ?_⟩
    simp [sum_range_succ, stack, b w' (by grind), e n n.lt_succ_self]

end Tower

theorem packing : PackingTheorem.{v} := by
  classical
  intro ι _ _ q M w₁ big few hw
  obtain ⟨η, n, fine, hη⟩ := exists_fine big few
  let u (i : ℕ) : ℝ := (i + 1) / (q + 2)
  have hu {i} (l : i ≤ q) : u i ∈ Set.Ioo 0 1 := ⟨by positivity, (div_lt_one (by positivity)).2 (by norm_cast; omega)⟩
  obtain ⟨σ, (σ0 : 0 < σ), later⟩ := (eventually_mem_nhdsWithin.and <| (eventually_all_finset (range q)).2 fun i l =>
    piece_least_le_exp_mul_least.{v} (u' := u (i + 1)) fine (hu (mem_range.1 l).le) ⟨by unfold u; gcongr; simp, (hu (mem_range.1 l)).2⟩ hw).exists
  refine ⟨σ, σ0, fun E L _ _ _ _ _ _ _ _ T R F v H one one' wR wF mean v0 far bound => ?_⟩
  have M0 : 0 < M := by linarith
  let D : Segments E ι η := ⟨R, F, v, one, .within_of_lawSupportedIn zero_le_one wR, fun x => .within_of_lawSupportedIn zero_le_one (wF x), mean, ⟨v0, by
    obtain ⟨x⟩ := ‹Nonempty ι›
    have a := d2_sq_le_dist wR (wF x)
    have b := dist_sq_le R (F x)
    rw [one] at b
    nlinarith [far x, fine.mesh.le, sq_nonneg (dist R (F x) - 1)]⟩, fun x => by linarith [far x]⟩
  have most (i : ℕ) : ∃ A : Finset ι, (A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, d2 (flagInterpolation (u i) R (F x)) (flagInterpolation (u i) R (F y)) ≤ M⁻¹) ∧
      D.Apart (u i) (M⁻¹ ^ 2 / 20) (log A.card) := by
    obtain ⟨A, a, b⟩ := Set.exists_max_image {A : Finset ι | ∀ x ∈ A, ∀ y ∈ A, d2 (flagInterpolation (u i) R (F x)) (flagInterpolation (u i) R (F y)) ≤ M⁻¹} card
      (Set.toFinite _) ⟨∅, by simp⟩
    exact ⟨A, ⟨card_pos.1 (b {Classical.arbitrary ι} (by simp [M0.le])), a⟩, fun K k => le_trans (Nat.cast_le.2 (b K fun x hx y hy =>
      le_of_sq_le_sq ((k x hx y hy).trans_eq (by ring)) (by positivity))) (le_exp_log _)⟩
  choose A near apart using most
  refine ⟨A, fun i _ => near i, ?_⟩
  let W := {c : ℝ × (Flag E → Flag L) // ∃ n, T.Weighs (Set.Icc σ w₁) n c.1 c.2}
  let none : W := ⟨(0, fun _ => 0), 0, .zero⟩
  have : Nonempty W := ⟨none⟩
  let P (c : W) : Piece E ι := ⟨L, T, c.1.2 R, fun x => c.1.2 (F x), c.2.choose_spec.holds D.withinOneSegments.bdd, fun x => c.2.choose_spec.holds (D.wF x).bdd⟩
  let gain (i) (c : W) := (P c).least (u i) / exp (v / 2 * c.1.1)
  have upper {i} (l : i ≤ q) (c) : gain i c ≤ exp ((1 - u i) * log (Fintype.card ι) + H) := by
    obtain ⟨n, h⟩ := c.2
    obtain ⟨w, m, e⟩ := h.exists
    obtain ⟨J, j, le, mom⟩ := bound w n m
    simp only [e w fun _ _ => rfl] at le mom
    have z : T.Holds (univ.sup' univ_nonempty (P c).F) := sup'_induction _ _ (fun _ a _ b => a.sup b) fun x _ => (P c).f x
    rw [div_le_iff₀ (exp_pos _), exp_add, mul_assoc, ← exp_add]
    exact (Tower.least_le (hu l) ((((P c).x.smul _).add (z.smul _)).shift _)).trans <|
      (price_layerIntegral_shift_le_exp_mul_moment (hu l) (P c).x.bdd (fun x => ((P c).f x).bdd) z.bdd fun x => le_sup' _ (mem_univ x)).trans <|
      mul_le_mul_of_nonneg_left ((moment_mono one_pos z.bdd (P c).x.bdd j (sup'_le _ _ fun x _ => le x)).trans mom) (exp_pos _).le
  let V (i) := ⨆ c, gain i c
  have le {i} (l : i ≤ q) (c) : gain i c ≤ V i := le_ciSup ⟨_, Set.forall_mem_range.2 (upper l)⟩ c
  have lower {i} (l : i ≤ q) : exp ((1 - u i) * log (Fintype.card ι)) ≤ V i := le_trans (by
    simp only [gain, none, mul_zero, exp_zero, div_one]
    exact Tower.le_least fun _ z => price_exp_le_layerIntegral_zero (hu l) one' z.bdd) (le l none)
  have pos {i} (l : i ≤ q) := (exp_pos _).trans_le (lower l)
  have step := sum_le_sum fun i (m : i ∈ range q) => show log (V i) - log (V (i + 1)) ≤ 2 + log (A i).card / (q + 2) by
    have l := mem_range.1 m
    have V0 := pos l.le
    obtain ⟨c, lt⟩ := exists_lt_of_lt_ciSup (show max (V i / exp σ) (V i * (4 / 5)) < V i from
      max_lt (div_lt_self V0 (one_lt_exp_iff.2 σ0)) (by linarith))
    rw [max_lt_iff, div_lt_iff₀ (exp_pos _)] at lt
    obtain ⟨n, h⟩ := c.2
    have k := later i m E D _ (P c) (apart i) ((div_pos_iff_of_pos_right (exp_pos _)).1 (lt_trans (by positivity) lt.2)) <|
      (eventually_ge_atTop n).mono fun N k w m => by
        refine ((div_le_iff₀ (exp_pos _)).1 ((le l.le ⟨(_, _), _, (h.mono k).succ (.inr m)⟩).trans lt.1.le)).trans_eq ?_
        simp only [gain, D, mul_add, exp_add]; field_simp
    replace k := (div_le_div_of_nonneg_right k (exp_pos (v / 2 * c.1.1)).le).trans
      ((mul_div_assoc ..).trans_le (mul_le_mul_of_nonneg_left (le l c) (by positivity)))
    have V1 := pos l
    rw [show (u (i + 1) - u i) * log (A i).card = log (A i).card / (q + 2) by simp only [u]; push_cast; ring] at k
    rw [sub_le_iff_le_add, log_le_iff_le_exp V0, exp_add, exp_add, exp_log V1]
    grw [← quadratic_le_exp_of_nonneg zero_le_two]
    linarith only [lt.2.trans_le k]
  rw [sum_range_sub' fun i => log (V i)] at step
  have a := (le_log_iff_exp_le (pos q.zero_le)).2 (lower q.zero_le)
  have b := (log_le_iff_le_exp (pos le_rfl)).2 (ciSup_le (upper le_rfl))
  simp only [fun i => log_div (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := ι))) (Nat.cast_ne_zero.2 (near i).1.card_ne_zero),
    sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, u, Nat.cast_zero] at step a b ⊢
  linear_combination step + a + b

end FiniteCoverTheory.Pack
