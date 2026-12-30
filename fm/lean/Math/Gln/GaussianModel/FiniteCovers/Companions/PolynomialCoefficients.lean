import Gln.GaussianModel.FiniteCovers.Companions.Defs
import Mathlib.Topology.Algebra.Polynomial

namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open Polynomial Matrix

namespace IsWeilPoly
variable {r a p ℓ : ℕ} {Q : ℤ[X]} (h : IsWeilPoly r a p Q)
include h

theorem abs_coeff_le (i) : |(Q.coeff i : ℝ)| ≤ 2 ^ r * (√p ^ a) ^ (Q.natDegree - i) := by
  have := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) i h.monic (IsAlgClosed.splits _) fun z m => (h.norm_root z m).le
  rw [coeff_map, eq_intCast, Complex.norm_intCast, mul_comm] at this
  refine this.trans ?_
  gcongr
  exact_mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos h.natDegree_le)

theorem abs_coeff_le_pow (one : 1 ≤ p) (i) : |(Q.coeff i : ℝ)| ≤ 2 ^ r * (p : ℝ) ^ (a * r) := by
  have l : (1 : ℝ) ≤ p := mod_cast one
  grw [h.abs_coeff_le, Real.sqrt_le_self_iff.2 (.inr l), ← pow_mul, Nat.sub_le, h.natDegree_le]

theorem abs_coeff_zero : |(Q.coeff 0 : ℝ)| = (√p ^ a) ^ Q.natDegree := by
  have s := IsAlgClosed.splits (Q.map (algebraMap ℤ ℂ))
  have := congrArg norm (s.coeff_zero_eq_prod_roots_of_monic (h.monic.map _))
  rw [coeff_map, eq_intCast, Complex.norm_intCast, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
  rw [this, ← h.monic.natDegree_map (algebraMap ℤ ℂ), s.natDegree_eq_card_roots]
  refine (map_multiset_prod (normHom (α := ℂ)) _).trans ?_
  rw [Multiset.map_congr rfl (f := normHom) h.norm_root]; simp [aroots]

theorem not_dvd (q : p.Prime) (l : ℓ.Prime) (ne : p ≠ ℓ) : ¬(ℓ : ℤ) ∣ Q.coeff 0 := fun d => by
  have : (Q.coeff 0 : ℝ) ^ 2 = p ^ (a * Q.natDegree) := by
    rw [← sq_abs, h.abs_coeff_zero, ← pow_mul _ a, pow_right_comm, Real.sq_sqrt p.cast_nonneg]
  have e : Q.coeff 0 ^ 2 = p ^ (a * Q.natDegree) := mod_cast this
  have : ℓ ∣ p ^ (a * Q.natDegree) := by zify; exact e ▸ d.pow two_ne_zero
  exact ne ((Nat.prime_dvd_prime_iff_eq l q).1 (l.dvd_of_dvd_pow this)).symm

end IsWeilPoly

theorem Obeys.sum_eq {Z : GaussianFoundations.Flow} {M : Rigid.Frame Z} {x θ Q} (h : Obeys (M.val x) θ Q) (i : Function.Injective M.val) (z : Z) :
    ∑ i ∈ .range (Q.natDegree + 1), (Q.coeff i : ℝ) • M.ρ (z * θ ^ i) *ᵥ x = 0 := i <| funext fun ζ => by
  rw [M.val_zero, ← h (ζ * z), Rigid.Frame.val, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← M.val_mulVec, ← M.val_smul]; rfl

end FiniteCoverTheory.FrobeniusIntegralMatrices
