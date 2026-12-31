import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteDifferences.PeriodicDivisibility

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Finset

theorem Iic_eq_piFinset_Iic {g : ℕ} (I : Fin g → ℕ) :
    Finset.Iic I = Fintype.piFinset fun i => Finset.Iic (I i) := by
  ext J; simp [Pi.le_def]

theorem mvMahlerCoeff_prod {R : Type*} [CommRing R] {g : ℕ} (h : Fin g → ℤ → R)
    (I : Fin g → ℕ) :
    mvMahlerCoeff (fun x => ∏ i, h i (x i)) I =
      ∏ i, ∑ j ∈ Finset.Iic (I i), ((-1 : R) ^ (I i - j) * ((I i).choose j : R)) * h i j := by
  unfold mvMahlerCoeff
  rw [Finset.prod_univ_sum, ← Iic_eq_piFinset_Iic]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

theorem sum_Iic_eq_fwdDiff {R : Type*} [CommRing R] (h : ℤ → R) (n : ℕ) :
    ∑ j ∈ Finset.Iic n, ((-1 : R) ^ (n - j) * (n.choose j : R)) * h j =
      (fwdDiff (1 : ℤ))^[n] h 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  have hI : Finset.Iic n = Finset.range (n + 1) := by
    ext j; simp
  rw [hI]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [zsmul_eq_mul]

open Classical in
theorem congrClassIndicator_eq_prod {R : Type*} [CommRing R] {g : ℕ} (q : ℕ) (a : Fin g → ℤ) :
    (congrClassIndicator q a : (Fin g → ℤ) → R) =
      fun x => ∏ i, (if (q : ℤ) ∣ x i - a i then (1 : R) else 0) := by
  funext x
  rw [Finset.prod_boole]
  simp [congrClassIndicator]

open Classical in
theorem indicatorMahlerCoeffDvd_thm : indicatorMahlerCoeffDvd := by
  intro p hp k g a I
  rw [congrClassIndicator_eq_prod,
    mvMahlerCoeff_prod (fun i (y : ℤ) => if ((p ^ k : ℕ) : ℤ) ∣ y - a i then (1 : ℤ) else 0) I,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [sum_Iic_eq_fwdDiff (fun y : ℤ => if ((p ^ k : ℕ) : ℤ) ∣ y - a i then (1 : ℤ) else 0)]
  refine AbsoluteGrothendieck.key_pow_div_dvd_fwdDiff_iterate_of_periodic (p : ℤ) (p ^ k) (pow_pos hp.pos k) ?_ _ ?_ (I i) 0
  · intro j hj hjk
    exact Nat.cast_dvd_cast (hp.dvd_choose_pow hj.ne' hjk.ne)
  · intro x
    have : x + ((p ^ k : ℕ) : ℤ) - a i = (x - a i) + ((p ^ k : ℕ) : ℤ) := by ring
    simp only [this, dvd_add_self_right]

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
