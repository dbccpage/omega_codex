import WitnessedDifference.GaussianWeightWidth

namespace WitnessedDifference.RelativePhasePairing
open FiniteHermitianization

/-- Diagonal of the Hermitian matrix with diagonal entries a,b
    and conjugate off-diagonal entries c and conj(c). -/
def energy (a b : Q) (c x y : GaussianRat) : Q :=
  a * gnorm x + b * gnorm y + 2 * (gmul (gconj x) (gmul c y)).re

theorem axis_readouts (a b : Q) (c x y : GaussianRat) :
    energy a b c x gzero = a * gnorm x ∧ energy a b c gzero y = b * gnorm y := by
  constructor <;> simp only [energy, gnorm, gmul, gconj, gzero] <;> rat_ring

theorem common_quarter_turn (a b : Q) (c x y : GaussianRat) :
    energy a b c (gmul gi x) (gmul gi y) = energy a b c x y := by
  have unit : gnorm gi = 1 := by decide +kernel
  simp only [energy, gnorm_mul, unit, Q.one_mul]
  simp only [gmul, gconj, gi]
  rat_ring

private theorem first_comparison (a b : Q) (c : GaussianRat) :
    energy a b c gone gone = energy a b c gone (gneg gone) ↔ c.re = 0 := by
  have delta : energy a b c gone gone - energy a b c gone (gneg gone) = c.re * 4 := by
    simp only [energy, gnorm, gmul, gconj, gone, gneg]
    rw [show (4 : Q) = 2 + 2 by decide]
    rat_ring
  constructor
  · intro same
    rw [same, Q.sub_eq_add_neg, Q.add_neg_cancel] at delta
    exact (Q.eq_div_iff (by decide : (4 : Q) ≠ 0)).mpr delta.symm |>.trans (Q.zero_div 4)
  · intro h
    simp only [energy, gnorm, gmul, gconj, gone, gneg, h]
    rat_ring

private theorem second_comparison (a b : Q) (c : GaussianRat) :
    energy a b c gone gi = energy a b c gone (gneg gi) ↔ c.im = 0 := by
  have delta : energy a b c gone (gneg gi) - energy a b c gone gi = c.im * 4 := by
    simp only [energy, gnorm, gmul, gconj, gone, gi, gneg]
    rw [show (4 : Q) = 2 + 2 by decide]
    rat_ring
  constructor
  · intro same
    rw [same, Q.sub_eq_add_neg, Q.add_neg_cancel] at delta
    exact (Q.eq_div_iff (by decide : (4 : Q) ≠ 0)).mpr delta.symm |>.trans (Q.zero_div 4)
  · intro h
    simp only [energy, gnorm, gmul, gconj, gone, gi, gneg, h]
    rat_ring

theorem two_comparisons_determine_cross_term (a b : Q) (c : GaussianRat) :
    (energy a b c gone gone = energy a b c gone (gneg gone) ∧
      energy a b c gone gi = energy a b c gone (gneg gi)) ↔ c = gzero := by
  rw [first_comparison, second_comparison]
  constructor
  · rintro ⟨re, im⟩
    exact gaussian_ext re im
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem relative_quarter_turn_iff_diagonal (a b : Q) (c : GaussianRat) :
    (∀ x y, energy a b c x (gmul gi y) = energy a b c x y) ↔ c = gzero := by
  constructor
  · intro invariant
    have flip (x y : GaussianRat) : energy a b c x (gneg y) = energy a b c x y := by
      have negated : gmul gi (gmul gi y) = gneg y := by
        rw [← gmul_assoc, gi_square]
        apply gaussian_ext <;> simp only [gmul, gneg, gone] <;> rat_ring
      rw [← negated, invariant, invariant]
    exact (two_comparisons_determine_cross_term a b c).mp
      ⟨(flip gone gone).symm, (flip gone gi).symm⟩
  · rintro rfl x y
    have unit : gnorm gi = 1 := by decide +kernel
    simp only [energy, gnorm_mul, unit, Q.one_mul]
    simp only [gmul, gzero]
    rat_ring

theorem neither_comparison_alone_suffices :
    gi ≠ gzero ∧ gone ≠ gzero ∧
      energy 2 2 gi gone gone = energy 2 2 gi gone (gneg gone) ∧
      energy 2 2 gone gone gi = energy 2 2 gone gone (gneg gi) := by
  decide +kernel

theorem coupled_rival_is_sum_of_squares (x y : GaussianRat) :
    energy 2 2 gone x y = gnorm x + gnorm y + gnorm (gadd x y) := by
  simp only [energy, gnorm, gmul, gconj, gone, gadd]
  rat_ring

theorem coupled_rival_disagrees_on_joint_state :
    energy 2 2 gone gone gone = 6 ∧ energy 2 2 gzero gone gone = 4 := by
  decide +kernel

open GaussianWeightWidth (blockMass thirds)

private def thirdPair (re im : Int) : GaussianRat := ⟨thirds re, thirds im⟩

theorem normalized_thirds_allow_distinct_couplings :
    let x := thirdPair 1 1
    let y := thirdPair 2 1
    let tail := thirdPair 1 0
    let half : GaussianRat := ⟨(1 : Q) / 2, 0⟩
    blockMass [x, tail] = thirds 1 ∧ blockMass [y, tail] = thirds 2 ∧
      energy 1 1 gzero x y + energy 1 1 gzero tail tail = 1 ∧
      energy 1 1 half x y + energy 1 1 half tail tail = (13 : Q) / 9 ∧
      energy 1 1 half x (gmul gi y) + energy 1 1 half tail (gmul gi tail) = (10 : Q) / 9 := by
  decide +kernel

#print axioms axis_readouts
#print axioms common_quarter_turn
#print axioms two_comparisons_determine_cross_term
#print axioms relative_quarter_turn_iff_diagonal
#print axioms neither_comparison_alone_suffices
#print axioms coupled_rival_is_sum_of_squares
#print axioms coupled_rival_disagrees_on_joint_state
#print axioms normalized_thirds_allow_distinct_couplings
end WitnessedDifference.RelativePhasePairing
