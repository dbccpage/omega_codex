import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols


namespace PadicSections
namespace MagnusFiltration
namespace TruncCoef

variable {X : Type}

theorem coef_add (P Q : FreeAlgebra ℤ X) (w : FreeMonoid X) :
    coef (P + Q) w = coef P w + coef Q w := by
  simp [coef, map_add, MonoidAlgebra.coeff_add]

theorem coef_sub (P Q : FreeAlgebra ℤ X) (w : FreeMonoid X) :
    coef (P - Q) w = coef P w - coef Q w := by
  simp [coef, map_sub, MonoidAlgebra.coeff_sub]

theorem coef_zero (w : FreeMonoid X) : coef (0 : FreeAlgebra ℤ X) w = 0 := by
  simp [coef]

theorem coef_smul (c : ℤ) (P : FreeAlgebra ℤ X) (w : FreeMonoid X) :
    coef (c • P) w = c * coef P w := by
  show (FreeAlgebra.equivMonoidAlgebraFreeMonoid (c • P)).coeff w = _
  rw [map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]; rfl

theorem freeMonoidWordWeight_mul (wt : X → ℕ) (u v : FreeMonoid X) : freeMonoidWordWeight wt (u * v) = freeMonoidWordWeight wt u + freeMonoidWordWeight wt v := by
  simp [freeMonoidWordWeight, FreeMonoid.toList_mul, List.map_append, List.sum_append]

theorem equiv_word (w : FreeMonoid X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (word ℤ w) = MonoidAlgebra.single w 1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [word, MonoidAlgebra.one_def]
  | of_mul x w ih =>
    have h : word ℤ (FreeMonoid.of x * w) = FreeAlgebra.ι ℤ x * word ℤ w := by
      simp [word, FreeMonoid.toList_mul, FreeMonoid.toList_of]
    rw [h, map_mul, ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single]

theorem coef_word [DecidableEq (FreeMonoid X)] (v w : FreeMonoid X) : coef (word ℤ v) w = if v = w then 1 else 0 := by
  simp [coef, equiv_word, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem expand (P : FreeAlgebra ℤ X) :
    P = ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff.support, coef P w • word ℤ w := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  rw [map_sum]
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (FreeAlgebra.equivMonoidAlgebraFreeMonoid P)]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, equiv_word, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl

theorem coef_mul (P Q : FreeAlgebra ℤ X) (w : FreeMonoid X) [DecidableEq (FreeMonoid X)] :
    coef (P * Q) w = ∑ u ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff.support,
      ∑ v ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid Q).coeff.support,
        if u * v = w then coef P u * coef Q v else 0 := by
  simp only [coef, map_mul]
  rw [MonoidAlgebra.coeff_mul]
  rfl

def J (p : ℕ) (wt : X → ℕ) (m : ℕ) (P : FreeAlgebra ℤ X) : Prop :=
  ∀ w, (p : ℤ) ^ (m - freeMonoidWordWeight wt w) ∣ coef P w

theorem J_mul (p : ℕ) (wt : X → ℕ) (a b : ℕ) (P Q : FreeAlgebra ℤ X)
    (hP : J p wt a P) (hQ : J p wt b Q) : J p wt (a + b) (P * Q) := by
  classical
  intro w
  rw [coef_mul]
  refine Finset.dvd_sum fun u _ => Finset.dvd_sum fun v _ => ?_
  split_ifs with h
  · subst h
    rw [freeMonoidWordWeight_mul]
    refine dvd_trans (pow_dvd_pow _ (show a + b - (freeMonoidWordWeight wt u + freeMonoidWordWeight wt v) ≤
      (a - freeMonoidWordWeight wt u) + (b - freeMonoidWordWeight wt v) by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul (hP u) (hQ v)
  · exact dvd_zero _

theorem J_zero (p : ℕ) (wt : X → ℕ) (P : FreeAlgebra ℤ X) : J p wt 0 P := by
  intro w; simp

theorem J_anti (p : ℕ) (wt : X → ℕ) {a b : ℕ} (h : a ≤ b) (P : FreeAlgebra ℤ X)
    (hP : J p wt b P) : J p wt a P := fun w =>
  dvd_trans (pow_dvd_pow _ (by omega)) (hP w)

theorem J_add (p : ℕ) (wt : X → ℕ) (m : ℕ) (P Q : FreeAlgebra ℤ X)
    (hP : J p wt m P) (hQ : J p wt m Q) : J p wt m (P + Q) := fun w => by
  rw [coef_add]; exact dvd_add (hP w) (hQ w)

theorem J_sub (p : ℕ) (wt : X → ℕ) (m : ℕ) (P Q : FreeAlgebra ℤ X)
    (hP : J p wt m P) (hQ : J p wt m Q) : J p wt m (P - Q) := fun w => by
  rw [coef_sub]; exact dvd_sub (hP w) (hQ w)

end TruncCoef
end MagnusFiltration
end PadicSections
