import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.GhostComponents
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.GridSurjective
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.SimplexZeros

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable {q : ℕ} [hq : Fact q.Prime] {w : ℕ} {σ : Type} [Fintype σ]

theorem cnt_le (k : ℕ) : Nat.card {m : σ × Fin w →₀ ℕ // Finsupp.weight (wt q w) m ≤ q ^ (w - 1) * k} ≤
    lv (card σ * w + 1) k * ∏ x : σ × Fin w, q ^ (w - 1 - x.2) := by
  have h0 := card_simplex (σ × Fin w) k
  rw [Fintype.card_prod, Fintype.card_fin] at h0
  haveI : Finite {d : σ × Fin w → ℕ // ∑ x, d x ≤ k} :=
    Nat.finite_of_card_ne_zero (by rw [h0]; exact (Nat.choose_pos (by omega)).ne')
  have hp : ∀ n, 0 < q ^ n := fun n => pow_pos hq.out.pos n
  refine (Nat.card_le_card_of_injective (β := {d : σ × Fin w → ℕ // ∑ x, d x ≤ k} × ∀ x : σ × Fin w, Fin (q ^ (w - 1 - x.2)))
    (fun m => (⟨fun x => m.1 x / q ^ (w - 1 - x.2), ?_⟩, fun x => ⟨m.1 x % q ^ (w - 1 - x.2), Nat.mod_lt _ (hp _)⟩)) fun m m' e => ?_).trans ?_
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ m.2) (hp (w - 1))
    rw [weight_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    generalize m.1 x = a
    rw [← wt_mul x, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  · refine Subtype.ext (Finsupp.ext fun x => ?_)
    have a : m.1 x / q ^ (w - 1 - x.2) = m'.1 x / q ^ (w - 1 - x.2) := congrFun (congrArg Subtype.val (congrArg Prod.fst e)) x
    have b : m.1 x % q ^ (w - 1 - x.2) = m'.1 x % q ^ (w - 1 - x.2) := congrArg Fin.val (congrFun (congrArg Prod.snd e) x)
    rw [← Nat.div_add_mod (m.1 x) (q ^ (w - 1 - x.2)), a, b, Nat.div_add_mod]
  · rw [Nat.card_prod, h0, Nat.card_pi]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, le_refl]
omit hq in
theorem mul_simplexCount_le_add_sq_mul (N k : ℕ) : (k + N) * lv (N + 1) (k + N) ≤ (k + N) * lv (N + 1) k + N ^ 2 * lv (N + 1) (k + N) := by
  rcases N with _ | n
  · simp
  have a := Nat.mul_le_mul_left (k + (n + 1)) (levelCount_add_le n k (n + 1))
  have b := Nat.mul_le_mul_left (n + 1) (mul_levelCount_le (n + 1) (k + (n + 1)))
  nlinarith
theorem grid_cnt (k : ℕ) :
    (k - (card σ * w) ^ 2 : ℝ) * Nat.card {m : σ × Fin w →₀ ℕ // Finsupp.weight (wt q w) m ≤ q ^ (w - 1) * k} ≤
      k * Nat.card {d : σ × Fin w → ℕ // ∑ x, d x + card σ * w ≤ k} * ∏ x : σ × Fin w, (q : ℝ) ^ (w - 1 - x.2) := by
  rcases le_total (k - (card σ * w) ^ 2 : ℝ) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)).trans (by positivity)
  have h1 : (card σ * w) ^ 2 ≤ k := by exact_mod_cast sub_nonneg.1 h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_self_pow two_ne_zero _).trans h1)
  have h0 := card_simplex (σ × Fin w) j
  rw [Fintype.card_prod, Fintype.card_fin] at h0
  simp only [add_le_add_iff_right]
  rw [h0]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (cnt_le _)) h).trans ?_
  have h2 := (Nat.cast_le (α := ℝ)).2 (mul_simplexCount_le_add_sq_mul (card σ * w) j)
  push_cast at h2 ⊢
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem gridStatement_holds : GridStmt q w := fun _ _ _ _ _ k => ⟨grid_onto k, grid_cnt k, mem_powerIdeal_iff_coeff_eq_zero, gh_nil⟩
theorem w2 : W2Stmt := ⟨zeroStmt, fun _ _ => ⟨dwork, tay, fun _ => ⟨tauStatement_holds, ghostStatement_holds, gridStatement_holds, vStmt⟩⟩⟩
end MumfordTateTateForms.AW
