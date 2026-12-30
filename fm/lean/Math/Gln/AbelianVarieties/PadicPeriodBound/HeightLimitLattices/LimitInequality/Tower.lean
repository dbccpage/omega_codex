import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Scaling

open Filter Topology Matrix Fintype NumberField
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.LC
open AbcFoundations HCone Tower Tower.Sight

variable {A : Arith} {n m : ℕ} {Ψ : (Fin m → Fin n) → ℤ} {ι κ : Type} {J I : ℕ} {w : ℕ → FreeGroup (ι × Fin n ⊕ κ)}
  {C₀ C : ℝ} {e : ℕ → (Fin m → Fin n) → ℤ} {gap ν r : ℕ → ℝ} {N lam N₀ ϱ R : ℕ → ℕ}
  (St : ∀ j, Stage A Ψ (e j) J w C₀ (gap j) (N j) (lam j) I (N₀ j) (ϱ j))
  (D : ∀ j, Datum Ψ (e j) C (ν j) (r j) (R j) (N j) (lam j) (N₀ j)) (h3 : ∀ j, 3 ≤ N₀ j)

include h3 in
theorem t_ge (j) : 1 ≤ Real.log (N₀ j) := by
  have : (3 : ℝ) ≤ N₀ j := by exact_mod_cast h3 j
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
include h3 in
theorem t_le (j) (k : ℕ) : Real.log (N₀ j) ≤ Real.log (N₀ j) ^ (k + 1) := le_self_pow₀ (t_ge h3 j) (by omega)

theorem B_pos (L : Type) [Field L] [NumberField L] : (1 : ℝ) ≤ card (B L) := by
  rw [← Module.finrank_eq_card_basis (integralBasis L)]
  exact_mod_cast Module.finrank_pos

include h3 in
theorem hlog (j) : Real.log (2 * card ((St j).G × B (D j).L) + 2) ≤ (2 + |C₀| + |C|) * Real.log (N₀ j) := by
  have a := B_pos (D j).L
  have b : (1 : ℝ) ≤ card (St j).G := by exact_mod_cast Fintype.card_pos
  have t := t_ge h3 j
  have h₁ : Real.log (2 * card ((St j).G × B (D j).L) + 2) ≤
      Real.log 2 + Real.log 2 + Real.log (card (St j).G) + Real.log (card (B (D j).L)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    simp only [card_prod, Nat.cast_mul]
    nlinarith [one_le_mul_of_one_le_of_one_le a b]
  have c := (St j).card_le
  have d := (D j).deg
  nlinarith [Real.log_two_lt_d9, le_abs_self C₀, le_abs_self C]

abbrev tower : Tower where
  U := hyperfilter ℕ
  le := Nat.hyperfilter_le_atTop
  L j := (D j).L
  G j := (St j).G
  π j := (St j).π
  H j := Real.log (N₀ j) ^ 4
  H_ge j := (t_ge h3 j).trans (t_le h3 j 3)
  small := ⟨2 + |C₀| + |C|, .of_forall fun j => by
    have h := mul_le_mul_of_nonneg_left (t_le h3 j 3) (show 0 ≤ 2 + |C₀| + |C| by positivity)
    refine ⟨?_, (hlog St D h3 j).trans h⟩
    obtain ⟨ω, a, b⟩ := (D j).small
    refine ⟨ω, a, fun x σ => (b x σ).trans (Real.exp_le_exp.2 (le_trans ?_ h))⟩
    nlinarith [t_ge h3 j, le_abs_self C, abs_nonneg C₀]⟩

theorem P_pos (j) : 0 < card (D j).P := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := (D j).share
  rw [h] at this
  have := B_pos (D j).L
  simp only [Nat.cast_zero, mul_zero] at *
  linarith

theorem tendsto_t (hN : Tendsto N₀ atTop atTop) : Tendsto (fun j => Real.log (N₀ j)) (hyperfilter ℕ) atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).mono_left Nat.hyperfilter_le_atTop

abbrev shallowPre (hN : Tendsto N₀ atTop atTop) : Pre (tower St D h3) where
  P j := (D j).P
  σ j := (D j).σ
  places j := (D j).places
  r j := Real.log (N₀ j) ^ 2
  et j := Real.log (N₀ j)
  hr j := (t_ge h3 j).trans (t_le h3 j 1)
  het := t_ge h3
  pos := P_pos D
  C := 2 + |C₀| + |C|
  hC := by positivity
  hlog := hlog St D h3
  lim := by
    refine squeeze_zero (fun j => ?_) (fun j => ?_) ((tendsto_t hN).const_div_atTop C)
    · have := t_ge h3 j; positivity
    · have t := t_ge h3 j
      have p : (0 : ℝ) < card (D j).P := by exact_mod_cast P_pos D j
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (D j).share (sq_nonneg (Real.log (N₀ j)))]

abbrev deepPre (hN : Tendsto N₀ atTop atTop)
    (hr : ∀ j, 1 ≤ lam j ∧ (lam j : ℝ) ^ n ^ m * Real.log (N₀ j) ^ 5 ≤ r j) (P' : ∀ j, Finset (D j).P)
    (hP : ∀ j, card (D j).P ≤ 2 * lam j ^ n ^ m * (P' j).card) : Pre (tower St D h3) where
  P j := P' j
  σ j p := (D j).σ p
  places j := ⟨fun p => (D j).places.1 p, (D j).places.2.comp Subtype.val_injective⟩
  r := r
  et j := Real.log (N₀ j) ^ 4
  hr j := le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (hr j).1))
    (one_le_pow₀ (t_ge h3 j))) (hr j).2
  het j := (t_ge h3 j).trans (t_le h3 j 3)
  pos j := by
    rw [card_coe]
    exact Nat.pos_of_mul_pos_left ((P_pos D j).trans_le (hP j))
  C := 2 + |C₀| + |C|
  hC := by positivity
  hlog j := (hlog St D h3 j).trans (mul_le_mul_of_nonneg_left (t_le h3 j 3) (by positivity))
  lim := by
    have r0 : ∀ j, 0 < r j := fun j => by
      have t := t_ge h3 j
      have l : (1 : ℝ) ≤ lam j := by exact_mod_cast (hr j).1
      exact lt_of_lt_of_le (by positivity) (hr j).2
    refine squeeze_zero (fun j => ?_) (fun j => ?_) ((tendsto_t hN).const_div_atTop (2 * |C|))
    · have := r0 j; positivity
    · have t := t_ge h3 j
      have p : (0 : ℝ) < (P' j).card := by exact_mod_cast Nat.pos_of_mul_pos_left ((P_pos D j).trans_le (hP j))
      have q : (card (D j).P : ℝ) ≤ 2 * lam j ^ n ^ m * (P' j).card := by exact_mod_cast hP j
      have := r0 j
      have s : (card (B (D j).L) : ℝ) ≤ |C| * (2 * lam j ^ n ^ m * (P' j).card) :=
        (D j).share.trans (mul_le_mul (le_abs_self C) q (by positivity) (abs_nonneg C))
      rw [card_coe, div_le_div_iff₀ (by positivity) (by positivity)]
      have a := mul_le_mul_of_nonneg_left s (show 0 ≤ Real.log (N₀ j) ^ 5 by positivity)
      have b := mul_le_mul_of_nonneg_left (hr j).2 (show 0 ≤ 2 * |C| * (P' j).card by positivity)
      linarith

end HeightLimitLattices.LC
