import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeSymbolDigitStatements

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem surfaceRing_iota_mul_iota_eq_zero (p g w n : ℕ) (hn : n ≤ w * 2) (i j : SL g) :
    SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) * SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ j) = 0 := by
  rw [← map_mul]
  have hr : SurfaceTruncRel p g w n ((p : FreeAlgebra ℤ (SL g)) ^ 0 * freeAlgebraWord [i, j]) 0 :=
    Or.inl ⟨rfl, 0, [i, j], by simp; omega, rfl⟩
  have h := RingQuot.mkRingHom_rel hr
  simp only [pow_zero, one_mul, freeAlgebraWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, map_zero] at h
  exact h

theorem one_add_pow_of_mul_self_eq_zero₃ {R : Type} [Ring R] (y : R) (hy : y * y = 0) (k : ℕ) :
    (1 + y) ^ k = 1 + (k : R) * y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    have : (k : R) * y * y = 0 := by rw [mul_assoc, hy, mul_zero]
    rw [mul_add, mul_one, add_mul, add_mul, one_mul, this, add_zero]
    abel

theorem map_pow_eq_natCast_smul_of_additive {p : ℕ} [Fact p.Prime] {g : ℕ} {F : Type} [Group F]
    (ab : F → (SL g → ℤ_[p])) (hab : ∀ a b, ab (a * b) = ab a + ab b) (y : F) (k : ℕ) :
    ab (y ^ k) = (k : ℤ_[p]) • ab y := by
  have h1 : ab 1 = 0 := by
    have := hab 1 1
    simp only [mul_one] at this
    exact (add_eq_left.mp this.symm)
  induction k with
  | zero => simp [h1]
  | succ k ih => rw [pow_succ, hab, ih]; push_cast; rw [add_smul, one_smul]

end MagnusRankThree
end PadicSections
