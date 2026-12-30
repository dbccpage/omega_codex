import Mathlib

namespace ArthurParameters.Spectator.Round

open Function Module

theorem exists_orthonormal {E : Type} [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E) (symm : ∀ x y, B x y = B y x) (nonneg : ∀ x, 0 ≤ B x x)
    {m : ℕ} (x : Fin m → E) {D : ℝ} (pos : 0 < D) (long : ∀ i, 2 * D ≤ B (x i) (x i)) (far : ∀ i j, i ≠ j → B (x i) (x j) ≤ D) :
    ∀ n : ℕ, 5 ^ n ≤ m → ∃ e : Fin n → E, ∀ a b, B (e a) (e b) = if a = b then 1 else 0
  | 0, _ => ⟨0, nofun⟩
  | n + 1, l => by
    classical
    replace l : 5 ^ n < m := (Nat.pow_lt_pow_succ (by decide)).trans_le l
    obtain ⟨e, he⟩ := exists_orthonormal B symm nonneg x pos long far n l.le
    let unit (z : E) := (√(B z z))⁻¹ • z
    have one {z} (h : 0 < B z z) : B (unit z) (unit z) = 1 := by simp [unit, ← mul_assoc, ← mul_inv, h.le, h.ne']
    by_contra no
    let T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ .pi fun a => B (e a)
    have norm (z) : ‖T z‖ ^ 2 = B z z := by
      let y := z - ∑ a, B (e a) z • e a
      have perp (a) : B (e a) y = 0 := by simp [y, he]
      have : B y y = 0 := (nonneg y).antisymm' <| not_lt.1 fun h => no ⟨Fin.cons (unit y) e, by
        simp [Fin.forall_fin_succ, one h, he, (Fin.succ_ne_zero _).symm, symm (unit y) (e _), show ∀ a, B (e a) (unit y) = 0 by simp [unit, perp]]⟩
      replace : B z y = 0 := by simpa [perp] using show B (z - ∑ a, B (e a) z • e a) y = 0 from this
      rw [EuclideanSpace.real_norm_sq_eq]
      exact .symm (by simpa [y, T, sq, symm z (e _), sub_eq_zero] using this)
    have p (i) : 0 < B (x i) (x i) := by linarith [long i]
    have sep (i j) (h : i ≠ j) : 1 ≤ ‖T (unit (x i)) - T (unit (x j))‖ := by
      have : B (unit (x i)) (unit (x j)) ≤ 1 / 2 := by
        simp only [unit, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_inv]
        refine inv_mul_le_of_le_mul₀ (by positivity) (by positivity) ((far i j h).trans ?_)
        calc D = √(2 * D) * √(2 * D) * (1 / 2) := by rw [Real.mul_self_sqrt (by positivity)]; ring
          _ ≤ _ := by gcongr <;> apply long
      rw [← map_sub, ← one_le_sq_iff₀ (norm_nonneg _), norm]
      simp only [map_sub, LinearMap.sub_apply, one (p _), symm (unit (x j)) (unit (x i))]
      linarith
    have := Besicovitch.card_le_of_separated (Finset.univ.image fun i => T (unit (x i)))
      (Finset.forall_mem_image.2 fun i _ => by nlinarith [(norm _).trans (one (p i))])
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun j _ h => sep i j fun e => h (e ▸ rfl))
    rw [Finset.card_image_of_injective _ fun i j e => by_contra fun h => (sep i j h).not_gt (by simp [e])] at this
    exact l.not_ge (by simpa using this)

end ArthurParameters.Spectator.Round
