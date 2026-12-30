import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

namespace Grand.Descent
open Finset
open scoped Nat

theorem exists_progression {α V : Type*} [AddCommGroup V] [Module ℚ V] (f : α → V) (H n : ℕ)
    (h : ∀ d : Fin (n + 1) → α, ∃ a : _ → ℤ, a ≠ 0 ∧ (∀ j, |a j| ≤ H) ∧ ∑ j, a j • f (d j) = 0) :
    ∃ u : Fin n → V, ∀ x, ∃ a : _ → ℤ, (∀ i, |a i| ≤ (H * H ! : ℕ)) ∧ ∑ i, a i • u i = f x := by
  induction n with
  | zero =>
    refine ⟨0, fun x => ⟨0, by simp, ?_⟩⟩
    obtain ⟨a, z, -, e⟩ := h fun _ => x
    have : a 0 ≠ 0 := fun e => z (funext (Fin.forall_fin_one.2 e))
    symm; simpa [← Int.cast_smul_eq_zsmul ℚ, this] using e
  | succ n ih =>
    by_cases k : ∀ d : Fin (n + 1) → α, ∃ a : _ → ℤ, a ≠ 0 ∧ (∀ j, |a j| ≤ H) ∧ ∑ j, a j • f (d j) = 0
    · obtain ⟨u, k⟩ := ih k
      refine ⟨Fin.cons 0 u, fun x => ?_⟩
      obtain ⟨a, l, e⟩ := k x
      exact ⟨Fin.cons 0 a, Fin.cases (by simp; positivity) l, by simpa [Fin.sum_univ_succ] using e⟩
    obtain ⟨d, k⟩ := not_forall.1 k
    refine ⟨fun i => (H ! : ℚ)⁻¹ • f (d i), fun x => ?_⟩
    obtain ⟨a, z, l, e⟩ := h (Fin.cons x d)
    rw [Fin.sum_univ_succ] at e
    simp only [Fin.cons_zero, Fin.cons_succ] at e
    have n : a 0 ≠ 0 := fun o => k ⟨(a ·.succ), fun o' => z (funext (Fin.cases o (congrFun o'))), fun _ => l _, by simpa [o] using e⟩
    obtain ⟨b, m⟩ : a 0 ∣ H ! := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by omega) (by zify; exact l 0)))
    have b₁ : |b| ≤ H ! := Int.le_of_dvd (by positivity) ((abs_dvd ..).2 (Dvd.intro_left _ m.symm))
    refine ⟨fun i => -(a i.succ * b), fun i => by rw [abs_neg, abs_mul]; push_cast; gcongr; exact l _, ?_⟩
    have : -(b / H ! : ℚ) • -(a 0 • f x) = f x := by
      rw [neg_smul_neg, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, div_mul_eq_mul_div, show (b * a 0 : ℚ) = (H ! : ℕ) by rw [mul_comm]; exact_mod_cast m.symm,
        div_self (by positivity), one_smul]
    rw [← this, neg_eq_of_add_eq_zero_right e, smul_sum]
    exact sum_congr rfl fun i _ => by simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; congr 1; push_cast; ring

theorem exists_length (n M : ℕ) : ∃ R : ℕ, ∀ (X p : ℕ) (α : (Fin n → ℤ) →+ ℤ), 0 < X → 0 < p →
    (∀ d : Fin n → ℤ, (∀ i, |d i| ≤ X) → |α d| ≤ M * p ∧ (α d = 0 → d = 0)) → ∃ u : Fin n → Fin n → ℚ, ∀ d : Fin n → ℤ, (∀ i, |d i| ≤ X) → ↑p ∣ α d →
      ∃ a : _ → ℤ, (∀ i, |a i| ≤ R) ∧ ∑ i, a i • u i = fun i => (d i : ℚ) := by
  obtain ⟨H, hH⟩ : ∃ H, H = (2 * (n + 1)) ^ n * (2 * M + 1) := ⟨_, rfl⟩
  refine ⟨H * H !, fun X p α x q h => ?_⟩
  have x : (0 : ℤ) < X := by simpa
  have q : (0 : ℤ) < p := by simpa
  refine (exists_progression (fun (d : {d : Fin n → ℤ // (∀ i, |d i| ≤ X) ∧ ↑p ∣ α d}) i => (d.1 i : ℚ)) H n fun d => ?_).imp
    fun u k d a b => k ⟨d, a, b⟩
  let v (a : Fin (n + 1) → Fin (H + 1)) : Fin n → ℤ := ∑ j, (a j : ℤ) • (d j).1
  have quot {z y : ℤ} {m : ℕ} (p : 0 < y) (l : |z| ≤ m * y) : z / y ∈ Icc (-m : ℤ) m :=
    mem_Icc.2 ⟨Int.le_ediv_of_mul_le p (by linarith [neg_abs_le z]), Int.ediv_le_of_le_mul p (le_of_abs_le l)⟩
  have card (m : ℕ) : #(Icc (-m : ℤ) m) = 2 * m + 1 := by simp; omega
  obtain ⟨a, -, b, -, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := univ)
    (t := (Fintype.piFinset fun _ : Fin n => Icc (-((n + 1) * H : ℕ) : ℤ) ((n + 1) * H : ℕ)) ×ˢ Icc (-M : ℤ) M)
    (f := fun a => (fun i => v a i / X, α (fun i => v a i % X) / p)) (by
      simp only [card_product, Fintype.card_piFinset, card, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun]
      calc _ ≤ (2 * (n + 1) * (H + 1)) ^ n * (2 * M + 1) := by gcongr; nlinarith
        _ = (H + 1) ^ n * H := by rw [mul_pow, mul_right_comm, ← hH, mul_comm]
        _ < _ := by rw [pow_succ]; gcongr; simp) fun a _ => mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => quot x (by
      simp only [v, Finset.sum_apply]
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (H * X : ℤ) fun j _ => ?_).trans (by simp [mul_assoc]))
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]; gcongr
      exacts [Fin.is_le _, (d j).2.1 i]),
    quot q (h _ fun i => by rw [abs_of_nonneg (Int.emod_nonneg _ x.ne')]; exact (Int.emod_lt_of_pos _ x).le).1⟩
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  have sub : v a - v b = (fun i => v a i % X) - fun i => v b i % X := funext fun i => by
    simp only [Pi.sub_apply, Int.emod_def, congrFun e i]; ring
  have dvd a : ↑p ∣ α (v a) := by rw [map_sum]; exact dvd_sum fun j _ => by rw [map_zsmul]; exact (d j).2.2.mul_left _
  refine ⟨fun j => a j - b j, fun z => ne (funext fun j => Fin.ext (by simpa [sub_eq_zero] using congrFun z j)),
    fun j => abs_le.2 (by have := (a j).2; have := (b j).2; dsimp; omega), ?_⟩
  have z := (h (v a - v b) fun i => by
    rw [sub]; exact abs_sub_le_of_nonneg_of_le (Int.emod_nonneg _ x.ne') (Int.emod_lt_of_pos _ x).le (Int.emod_nonneg _ x.ne') (Int.emod_lt_of_pos _ x).le).2 (by
    have := map_sub α _ _ ▸ dvd_sub (dvd a) (dvd b)
    rw [sub, map_sub] at this ⊢
    have := (Int.modEq_iff_dvd.2 this).eq
    rw [Int.emod_def, Int.emod_def (α _), e'] at this; linarith)
  ext i
  simpa [v, sub_mul] using congrArg (Int.cast (R := ℚ)) (congrFun z i)

end Grand.Descent
