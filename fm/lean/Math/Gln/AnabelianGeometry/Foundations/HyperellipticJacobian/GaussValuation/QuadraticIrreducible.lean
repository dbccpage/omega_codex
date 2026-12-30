import Mathlib
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.GaussValuation.SquareRoots

noncomputable section

open Polynomial

namespace PadicSections
namespace J

theorem irreducible_X_sq_sub_C_of_squarefree {k : Type*} [Field k] (h : k[X]) (hsq : Squarefree h) (hd : 1 ≤ h.natDegree) :
    Irreducible (X ^ 2 - C (algebraMap k[X] (FractionRing k[X]) h)) := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two ?_
  intro b hb
  obtain ⟨s, hs⟩ := sqrt_of_frac (L := FractionRing k[X]) h b hb
  exact not_sq_of_squarefree_of_natDegree_pos h s hsq hd hs

theorem adjoinRoot_mk_linear_ne_zero {K : Type*} [Field K] (a : K) (u v : K) (huv : u ≠ 0 ∨ v ≠ 0) :
    AdjoinRoot.mk (X ^ 2 - C a) (C u + C v * X) ≠ 0 := by
  intro h0
  rw [AdjoinRoot.mk_eq_zero] at h0
  have hr : (C u + C v * X : K[X]) ≠ 0 := by
    intro h1
    rcases huv with hu | hv
    · apply hu; simpa using congrArg (fun r => r.coeff 0) h1
    · apply hv; simpa using congrArg (fun r => r.coeff 1) h1
  have h2 := natDegree_le_of_dvd h0 hr
  rw [natDegree_X_pow_sub_C] at h2
  have h3 : (C u + C v * X : K[X]).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le v X).trans natDegree_X_le
  omega

end J
end PadicSections

end
