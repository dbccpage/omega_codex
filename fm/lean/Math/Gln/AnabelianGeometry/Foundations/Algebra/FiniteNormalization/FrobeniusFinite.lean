import Mathlib

namespace PadicSections.G.FrobeniusFiniteness

open MvPolynomial

theorem frob_isIntegral (R : Type) [CommRing R] (p e : ℕ) [ExpChar R p] :
    (iterateFrobenius R p e).IsIntegral := by
  intro x
  refine ⟨Polynomial.X ^ (p ^ e) - Polynomial.C x,
    Polynomial.monic_X_pow_sub_C x (pow_ne_zero _ (expChar_ne_zero R p)), ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, iterateFrobenius_def]

theorem frob_finiteType (k : Type) [Field k] (p e s : ℕ) [ExpChar k p] [PerfectRing k p]
    [ExpChar (MvPolynomial (Fin s) k) p] :
    (iterateFrobenius (MvPolynomial (Fin s) k) p e).FiniteType := by
  classical
  let _ : Algebra (MvPolynomial (Fin s) k) (MvPolynomial (Fin s) k) :=
    (iterateFrobenius (MvPolynomial (Fin s) k) p e).toAlgebra
  have key : ∀ f : MvPolynomial (Fin s) k,
      f ∈ Algebra.adjoin (MvPolynomial (Fin s) k)
        ((Finset.univ.image (fun i : Fin s => (X i : MvPolynomial (Fin s) k)) : Finset _) :
          Set (MvPolynomial (Fin s) k)) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have : (C a : MvPolynomial (Fin s) k) =
          algebraMap (MvPolynomial (Fin s) k) (MvPolynomial (Fin s) k)
            (C ((iterateFrobeniusEquiv k p e).symm a)) := by
        change _ = iterateFrobenius _ p e _
        rw [iterateFrobenius_def, ← map_pow, ← iterateFrobenius_def,
          ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add f g hf hg => exact Subalgebra.add_mem _ hf hg
    | mul_X f i hf =>
      refine Subalgebra.mul_mem _ hf (Algebra.subset_adjoin ?_)
      simp
  exact ⟨⟨_, eq_top_iff.mpr fun f _ => key f⟩⟩

theorem frob_finite (k : Type) [Field k] (p e s : ℕ) [ExpChar k p] [PerfectRing k p]
    [ExpChar (MvPolynomial (Fin s) k) p] :
    (iterateFrobenius (MvPolynomial (Fin s) k) p e).Finite :=
  (frob_isIntegral _ p e).to_finite (frob_finiteType k p e s)

end PadicSections.G.FrobeniusFiniteness
