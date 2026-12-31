import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Monomials
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section De
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  (S : Sv P r)

theorem eq_sum_discMonomial_of_projection_eq (y : S.K) (hy : S.C.h y = y) :
    y = ∑ q ∈ S.D.Γ, S.C.c (po (S.C.co y) q) * DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ)) := by
  obtain ⟨h1, h2⟩ := (S.C.ft y).2.2.2.1 hy
  apply eq_of_laurentCoeff_eq S.C.toLr
  funext j i
  rw [map_sum]
  simp only [Finset.sum_apply, coeff_const_mul_expansion, coeff_discMonomial_apply]
  by_cases hi : 0 ≤ i
  · rw [h1 j i hi]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    rw [if_neg]; · simp
    rintro ⟨-, rfl⟩; omega
  · push Not at hi
    set q0 : PolarIndex r := (j, (-i - 1).toNat) with hq0
    have hi0 : -((q0.2 : ℤ) + 1) = i := by
      simp only [hq0]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have hcq : S.C.co y j i = po (S.C.co y) q0 := by unfold po; rw [hi0]
    rw [Finset.sum_eq_single q0]
    · rw [if_pos ⟨rfl, hi0.symm⟩, mul_one, hcq]
    · intro q _ hq
      rw [if_neg, mul_zero]
      rintro ⟨hj, hii⟩
      apply hq
      refine Prod.ext hj.symm ?_
      have : (q.2 : ℤ) = q0.2 := by omega
      exact_mod_cast this
    · intro hq0n
      rw [h2 q0 hq0n, zero_mul]
end De
end PadicSections.G.LocalCurveModels
