import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open Finset
noncomputable section

section Dg
variable {A : Type} [CommRing A]

theorem mem_antidiagonal_iff_add_eq {q : ℕ × ℕ} {k : ℕ} : q ∈ antidiagonal k ↔ q.1 + q.2 = k := by simp

theorem sum_antidiagonal_interchange (F : ℕ → ℕ → ℕ → ℕ → A) (k : ℕ) :
    ∑ q ∈ antidiagonal k, ∑ a ∈ antidiagonal q.1, ∑ b ∈ antidiagonal q.2, F a.1 b.1 a.2 b.2 =
    ∑ u ∈ antidiagonal k, ∑ x ∈ antidiagonal u.1, ∑ y ∈ antidiagonal u.2, F x.1 x.2 y.1 y.2 := by
  simp_rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun y _ => ⟨(y.2.1.1 + y.2.2.1, y.2.1.2 + y.2.2.2), ⟨(y.2.1.1, y.2.2.1), (y.2.1.2, y.2.2.2)⟩⟩)
    (fun y _ => ⟨(y.2.1.1 + y.2.2.1, y.2.1.2 + y.2.2.2), ⟨(y.2.1.1, y.2.2.1), (y.2.1.2, y.2.2.2)⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨q1, q2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ h
    simp only [Finset.mem_sigma, mem_antidiagonal_iff_add_eq, and_true, true_and] at h ⊢
    omega
  · rintro ⟨⟨q1, q2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ h
    simp only [Finset.mem_sigma, mem_antidiagonal_iff_add_eq, and_true, true_and] at h ⊢
    omega
  · rintro ⟨⟨q1, q2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ h
    simp only [Finset.mem_sigma, mem_antidiagonal_iff_add_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2 h3
    rfl
  · rintro ⟨⟨q1, q2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ h
    simp only [Finset.mem_sigma, mem_antidiagonal_iff_add_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2 h3
    rfl
  · rintro ⟨⟨q1, q2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    rfl

def diagonalCoeff (f : PowerSeries (PowerSeries A)) (k : ℕ) : A :=
  ∑ q ∈ antidiagonal k, PowerSeries.coeff q.2 (PowerSeries.coeff q.1 f)

theorem diagonalCoeff_mul (f g : PowerSeries (PowerSeries A)) (k : ℕ) :
    diagonalCoeff (f * g) k = ∑ u ∈ antidiagonal k, diagonalCoeff f u.1 * diagonalCoeff g u.2 := by
  simp only [diagonalCoeff, PowerSeries.coeff_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact (sum_antidiagonal_interchange (fun w x y z => PowerSeries.coeff x (PowerSeries.coeff w f) *
    PowerSeries.coeff z (PowerSeries.coeff y g)) k).trans (Finset.sum_congr rfl fun u _ => Finset.sum_comm)

def diagonalSeriesHom : PowerSeries (PowerSeries A) →+* PowerSeries A where
  toFun f := PowerSeries.mk (diagonalCoeff f)
  map_one' := by
    ext k
    simp only [PowerSeries.coeff_mk, diagonalCoeff, PowerSeries.coeff_one]
    rcases k with _ | k
    · simp
    · refine Finset.sum_eq_zero fun q hq => ?_
      rw [mem_antidiagonal_iff_add_eq] at hq
      by_cases h : q.1 = 0
      · rw [if_pos h, PowerSeries.coeff_one, if_neg (by omega)]
      · rw [if_neg h, map_zero]
  map_mul' f g := by
    ext k
    rw [PowerSeries.coeff_mk, diagonalCoeff_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
  map_zero' := by
    ext k
    simp [diagonalCoeff]
  map_add' f g := by
    ext k
    simp [diagonalCoeff, Finset.sum_add_distrib]

theorem coeff_diagonalSeriesHom (f : PowerSeries (PowerSeries A)) (k : ℕ) :
    PowerSeries.coeff k (diagonalSeriesHom f) = ∑ q ∈ antidiagonal k, PowerSeries.coeff q.2 (PowerSeries.coeff q.1 f) := by
  simp [diagonalSeriesHom, diagonalCoeff]

end Dg

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
