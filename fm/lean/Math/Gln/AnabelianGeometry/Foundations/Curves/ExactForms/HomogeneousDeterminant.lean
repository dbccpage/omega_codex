import Mathlib

namespace PadicSections
namespace G

open MvPolynomial

theorem j0PolC_det_hom {ι σ R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (w : σ → ℕ)
    (A : Matrix ι ι (MvPolynomial σ R)) (m : ℕ)
    (h : ∀ i j, (A i j).IsWeightedHomogeneous w m) :
    A.det.IsWeightedHomogeneous w (Fintype.card ι * m) := by
  rw [Matrix.det_apply]
  apply IsWeightedHomogeneous.sum
  intro τ _
  have hp : (∏ i, A (τ i) i).IsWeightedHomogeneous w (Fintype.card ι * m) := by
    have := IsWeightedHomogeneous.prod (w := w) Finset.univ (fun i => A (τ i) i) (fun _ => m)
      (fun i _ => h _ _)
    simpa [Finset.sum_const, smul_eq_mul] using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.neg

end G
end PadicSections
