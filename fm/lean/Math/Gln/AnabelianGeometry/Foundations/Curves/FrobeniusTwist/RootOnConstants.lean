import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.RootIsomorphism

noncomputable section

open Classical

namespace PadicSections.G.TwistIsomorphismOnConstants

theorem pow_inj {B : Type} [Field B] (p : ℕ) [Fact p.Prime] [CharP B p] (i : ℕ) :
    Function.Injective (fun y : B => y ^ p ^ i) := by
  intro a b h
  exact (iterateFrobenius_inj B p i) (by simpa [iterateFrobenius_def] using h)

theorem theta_alg {R A B : Type} [Field R] [Field A] [Field B] [Algebra R A] [Algebra R B]
    (p : ℕ) [Fact p.Prime] [CharP B p] [CharP R p] [PerfectRing R p] (i : ℕ) (Θ : A ≃+* B)
    (j : A →+* B) (hΘ : ∀ x, (Θ x) ^ p ^ i = j x) (hj : ∀ c : R, j (algebraMap R A c) = algebraMap R B c)
    (c : R) : Θ (algebraMap R A c) = algebraMap R B ((iterateFrobeniusEquiv R p i).symm c) := by
  apply pow_inj p i
  simp only
  rw [hΘ, hj, ← map_pow]
  congr 1
  have := (iterateFrobeniusEquiv R p i).apply_symm_apply c
  rw [iterateFrobeniusEquiv_apply] at this
  exact this.symm

end PadicSections.G.TwistIsomorphismOnConstants
