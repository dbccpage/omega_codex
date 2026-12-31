import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Defs

namespace PadicSections
namespace H

open Polynomial

noncomputable abbrev ArtinSchreierPolynomial (q : ℕ) (k : Type) [Field k] : Polynomial (Polynomial k) :=
  Polynomial.X ^ q - Polynomial.X - Polynomial.C (Polynomial.X ^ 2)

theorem monic_artinSchreierPolynomial (q : ℕ) (k : Type) [Field k] (hq : 2 ≤ q) : (ArtinSchreierPolynomial q k).Monic := by
  unfold ArtinSchreierPolynomial
  have h0 : degree (X : (k[X])[X]) < degree ((X : (k[X])[X]) ^ q) := by
    rw [degree_X, degree_X_pow]; exact_mod_cast (by omega : 1 < q)
  have h1 : ((X : (k[X])[X]) ^ q - X).Monic := (monic_X_pow q).sub_of_left h0
  apply h1.sub_of_left
  rw [degree_sub_eq_left_of_degree_lt h0, degree_X_pow]
  exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < q))

theorem natDegree_artinSchreierPolynomial (q : ℕ) (k : Type) [Field k] (hq : 2 ≤ q) :
    (ArtinSchreierPolynomial q k).natDegree = q := by
  unfold ArtinSchreierPolynomial
  have h0 : natDegree (X : (k[X])[X]) < natDegree ((X : (k[X])[X]) ^ q) := by
    rw [natDegree_X, natDegree_X_pow]; omega
  have h1 : natDegree ((X : (k[X])[X]) ^ q - X) = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt h0, natDegree_X_pow]
  rw [natDegree_sub_eq_left_of_natDegree_lt, h1]
  rw [natDegree_C, h1]; omega

noncomputable def ArtinSchreierMonomialBasis (q : ℕ) (k : Type) [Field k] (hq : 2 ≤ q) :
    Module.Basis (ℕ × Fin q) k (ArtinSchreierRing q k) :=
  Module.Basis.smulTower (Polynomial.basisMonomials k)
    ((AdjoinRoot.powerBasis' (monic_artinSchreierPolynomial q k hq)).basis.reindex
      (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_artinSchreierPolynomial q k hq])))

theorem artinSchreierMonomialBasis_apply (q : ℕ) (k : Type) [Field k] (hq : 2 ≤ q) (i : ℕ) (j : Fin q) :
    ArtinSchreierMonomialBasis q k hq (i, j) =
      AdjoinRoot.of (ArtinSchreierPolynomial q k) (X ^ i) * AdjoinRoot.root (ArtinSchreierPolynomial q k) ^ (j : ℕ) := by
  simp [ArtinSchreierMonomialBasis, Module.Basis.smulTower_apply, Algebra.smul_def, X_pow_eq_monomial]

variable (q : ℕ) (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)]

theorem algebraMap_artinSchreierMonomialBasis (hq : 2 ≤ q) (i : ℕ) (j : Fin q) :
    algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) (ArtinSchreierMonomialBasis q k hq (i, j)) =
      ArtinSchreierBaseCoord q k ^ i * ArtinSchreierRoot q k ^ (j : ℕ) := by
  rw [artinSchreierMonomialBasis_apply, map_mul, map_pow (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)),
    map_pow (AdjoinRoot.of (ArtinSchreierPolynomial q k)), map_pow (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k))]
  rfl

omit [IsDomain (ArtinSchreierRing q k)] in
theorem linearIndependent_artinSchreierMonomialBasis (hq : 2 ≤ q) :
    LinearIndependent k (fun x => algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) (ArtinSchreierMonomialBasis q k hq x)) :=
  (ArtinSchreierMonomialBasis q k hq).linearIndependent.map'
    ((Algebra.linearMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)).restrictScalars k)
    (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)))

theorem artinSchreierRoot_pow_sub_self : ArtinSchreierRoot q k ^ q - ArtinSchreierRoot q k = ArtinSchreierBaseCoord q k ^ 2 := by
  have h := AdjoinRoot.eval₂_root (ArtinSchreierPolynomial q k)
  simp only [ArtinSchreierPolynomial, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h
  have h2 := congrArg (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)) h
  rw [map_sub, map_sub, map_pow (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)), map_zero,
    sub_eq_zero] at h2
  unfold ArtinSchreierRoot ArtinSchreierBaseCoord
  rw [h2, map_pow (AdjoinRoot.of (ArtinSchreierPolynomial q k)), map_pow (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k))]

theorem artinSchreierBaseCoord_not_isIntegral (hq : 2 ≤ q) : ¬ IsIntegral k (ArtinSchreierBaseCoord q k) := by
  rintro ⟨p, hp, hpt⟩
  have hli : LinearIndependent k (fun i : ℕ => ArtinSchreierBaseCoord q k ^ i) := by
    have := (linearIndependent_artinSchreierMonomialBasis q k hq).comp (fun i : ℕ => (i, (⟨0, by omega⟩ : Fin q)))
      (fun a b h => by simpa using h)
    convert this using 1
    funext i
    simp [algebraMap_artinSchreierMonomialBasis]
  have h0 : (aeval (ArtinSchreierBaseCoord q k) p) = 0 := by rwa [aeval_def]
  rw [aeval_eq_sum_range] at h0
  have hc := linearIndependent_iff'.mp hli (Finset.range (p.natDegree + 1)) (fun i => p.coeff i) h0
    p.natDegree (by simp)
  have := hp.coeff_natDegree
  rw [hc] at this
  exact zero_ne_one this

end H
end PadicSections
