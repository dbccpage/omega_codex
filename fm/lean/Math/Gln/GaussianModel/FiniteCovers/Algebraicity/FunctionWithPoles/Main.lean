import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.PrescribedPoles
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Residue.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Roots.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Seesaw.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.Main

namespace FiniteCoverTheory.DivisibilityMarkings

theorem Arithmetic.hasRoots {X : Primes} (A : Arithmetic X) (h : ∀ I, (A.theory I).HasSeesaw) :
    HasRoots (Fintype.card X.G) X.Split := rootsTheorem legsTheorem graphTheorem residueTheorem X A h

theorem Laws.hasRoots {G : Type} [Group G] [Finite G] {W : Ground G} (L : Laws W) : HasRoots (Nat.card G) W.Split := by
  have := Fintype.ofFinite G
  intro κ one
  obtain ⟨P, F, le, irr, pos, deg, coeff, most⟩ := L.forPrimes.arithmetic.hasRoots L.forPrimes.hasSeesaw κ one
  refine ⟨P, F, le, irr, pos, deg, coeff, le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) most⟩
  refine Nat.cast_le.2 (Finset.card_le_card fun p h => ?_)
  simp only [Finset.mem_filter, Nat.card_eq_fintype_card (α := G)] at h ⊢
  refine ⟨h.1, ⟨h.2.1, ?_⟩, h.2.2⟩
  rintro rfl
  have : 2 < Real.exp P := by linarith [Real.add_one_lt_exp (x := P) (by linarith)]
  simp [window, this.not_ge] at h

end FiniteCoverTheory.DivisibilityMarkings
