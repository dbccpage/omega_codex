import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
noncomputable section
open MvPolynomial

def homogenizeRatios {K : Type*} [Field K] {k : ℕ} (P : MvPolynomial (Fin k) K) (N : ℕ) : MvPolynomial (Fin k ⊕ Fin k) K :=
  ∑ e ∈ P.support, C (coeff e P) * ∏ j, X (Sum.inl j) ^ e j * X (Sum.inr j) ^ (N - e j)

theorem support_apply_le_totalDegree {K : Type*} [Field K] {k : ℕ} (P : MvPolynomial (Fin k) K) {e : Fin k →₀ ℕ}
    (he : e ∈ P.support) (j : Fin k) : e j ≤ P.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  exact le_trans (Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) h1

theorem homogenizeRatios_hom {K : Type*} [Field K] {k : ℕ} (P : MvPolynomial (Fin k) K) :
    (homogenizeRatios P P.totalDegree).IsHomogeneous (k * P.totalDegree) := by
  apply IsHomogeneous.sum
  intro e he
  have h2 : IsHomogeneous (∏ j, X (Sum.inl j) ^ e j * X (Sum.inr j) ^ (P.totalDegree - e j) :
      MvPolynomial (Fin k ⊕ Fin k) K) (∑ j : Fin k, (e j + (P.totalDegree - e j))) := by
    apply IsHomogeneous.prod
    intro j _
    exact (isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)
  have h3 : (∑ j : Fin k, (e j + (P.totalDegree - e j))) = k * P.totalDegree := by
    rw [Finset.sum_congr rfl (fun j _ => Nat.add_sub_cancel' (support_apply_le_totalDegree P he j))]
    simp
  rw [h3] at h2
  simpa using h2.C_mul (coeff e P)

theorem homogenizeRatios_eval {K L : Type*} [Field K] [Field L] [Algebra K L] {k : ℕ} (P : MvPolynomial (Fin k) K)
    (a b : Fin k → L) (hb : ∀ j, b j ≠ 0) :
    aeval (Sum.elim a b) (homogenizeRatios P P.totalDegree) =
      (∏ j, b j ^ P.totalDegree) * aeval (fun j => a j / b j) P := by
  rw [show aeval (fun j => a j / b j) P = ∑ d ∈ P.support, algebraMap K L (coeff d P) * ∏ i, (a i / b i) ^ d i from by
    rw [aeval_eq_eval₂Hom, coe_eval₂Hom, CompatibilityTheory.MvPolynomial.eval₂_eq']]
  unfold homogenizeRatios
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [map_mul, aeval_C, map_prod]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr]
  have hle := support_apply_le_totalDegree P he j
  rw [div_pow, ← Nat.add_sub_cancel' hle, pow_add, Nat.add_sub_cancel_left]
  field_simp [hb j]

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
