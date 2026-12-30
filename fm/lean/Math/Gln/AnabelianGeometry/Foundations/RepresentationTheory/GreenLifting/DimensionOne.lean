import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.KroneckerProductTrace

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

private theorem charpoly_one_one {k : Type} [Field k] (A : Matrix (Fin 1) (Fin 1) k) :
    A.charpoly = X - C (A 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]

private theorem eigenvalueSum_fin_one {k : Type} [Field k] {G : Type} [Group G] (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin 1) k) (g : G) :
    tf t U g = t (((U g).1 : Matrix (Fin 1) (Fin 1) k) 0 0) := by
  rw [tf, charpoly_one_one, Polynomial.roots_X_sub_C]
  simp

private theorem eigenvalueSum_fin_zero {k : Type} [Field k] {G : Type} [Group G] (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin 0) k) (g : G) : tf t U g = 0 := by
  have h : ((U g).1 : Matrix (Fin 0) (Fin 0) k).charpoly = 1 := by
    rw [Matrix.charpoly, Matrix.det_isEmpty]
  rw [tf, h, Polynomial.roots_one]
  simp

private theorem entry_mul {k : Type} [Field k] {G : Type} [Group G]
    (U : G →* Matrix.GeneralLinearGroup (Fin 1) k) (g h : G) :
    ((U (g * h)).1 : Matrix (Fin 1) (Fin 1) k) 0 0
      = ((U g).1 : Matrix (Fin 1) (Fin 1) k) 0 0 * ((U h).1 : Matrix (Fin 1) (Fin 1) k) 0 0 := by
  simp [map_mul, Units.val_mul, Matrix.mul_apply]

private theorem entry_pow {k : Type} [Field k] {G : Type} [Group G]
    (U : G →* Matrix.GeneralLinearGroup (Fin 1) k) (g : G) (n : ℕ) :
    ((U (g ^ n)).1 : Matrix (Fin 1) (Fin 1) k) 0 0 = ((U g).1 : Matrix (Fin 1) (Fin 1) k) 0 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, entry_mul, ih, pow_succ]

private theorem entry_root {k : Type} [Field k] {G : Type} [Group G] [Finite G]
    (U : G →* Matrix.GeneralLinearGroup (Fin 1) k) (g : G) :
    ((U g).1 : Matrix (Fin 1) (Fin 1) k) 0 0 ^ Nat.card G = 1 := by
  rw [← entry_pow, pow_card_eq_one']
  simp

theorem L1_holds : L1 := by
  intro k _ _ G _ _ m t U hG hm
  interval_cases m
  · refine ⟨0, 0, 1, 1, fun g => ?_⟩
    rw [eigenvalueSum_fin_zero]; simp
  · have hmul : ∀ g h : G, t (((U (g * h)).1 : Matrix (Fin 1) (Fin 1) k) 0 0)
        = t (((U g).1 : Matrix (Fin 1) (Fin 1) k) 0 0) * t (((U h).1 : Matrix (Fin 1) (Fin 1) k) 0 0) := by
      intro g h
      rw [entry_mul]
      exact hG.1 _ _ (entry_root U g) (entry_root U h)
    have h1 : ((U 1).1 : Matrix (Fin 1) (Fin 1) k) 0 0 = 1 := by simp
    have ht1 : t 1 = t 1 * t 1 := by
      have := hmul 1 1
      rwa [mul_one, h1] at this
    have hq : t 1 * (t 1 - 1) = 0 := by linear_combination -ht1
    rcases mul_eq_zero.mp hq with h0 | h0
    · refine ⟨0, 0, 1, 1, fun g => ?_⟩
      have : t (((U g).1 : Matrix (Fin 1) (Fin 1) k) 0 0) = 0 := by
        have := hmul g 1
        rw [mul_one, h1, h0, mul_zero] at this
        exact this
      rw [eigenvalueSum_fin_one, this]; simp
    · let φ : G →* ℂ :=
        { toFun := fun g => t (((U g).1 : Matrix (Fin 1) (Fin 1) k) 0 0)
          map_one' := by
            show t (((U 1).1 : Matrix (Fin 1) (Fin 1) k) 0 0) = 1
            rw [h1]; exact sub_eq_zero.mp h0
          map_mul' := hmul }
      let ρ : G →* Matrix.GeneralLinearGroup (Fin 1) ℂ :=
        BlockKroneckerTrace.toGL ((Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom.comp φ)
      refine ⟨1, 0, ρ, 1, fun g => ?_⟩
      rw [eigenvalueSum_fin_one]
      simp [ρ, φ, BlockKroneckerTrace.toGL_val]

end GreenBrauerCharacters
end G
end PadicSections
