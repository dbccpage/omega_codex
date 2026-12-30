import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.CharpolyStatements

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

private theorem scalar_sub_aeval_eq_charmatrix_mul_key {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (g : K[X]) :
    ∃ Q : Matrix n n K[X], Matrix.scalar n g - (aeval M g).map C = M.charmatrix * Q := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Q1, h1⟩ := hp
    obtain ⟨Q2, h2⟩ := hq
    refine ⟨Q1 + Q2, ?_⟩
    rw [map_add, map_add, Matrix.map_add _ (map_add C), mul_add, ← h1, ← h2]
    abel
  | monomial k c =>
    have hc : Commute (Matrix.scalar n (X : K[X])) (M.map C) :=
      Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
    refine ⟨C c • ∑ i ∈ Finset.range k, (Matrix.scalar n (X : K[X])) ^ i * (M.map C) ^ (k - 1 - i), ?_⟩
    rw [Matrix.mul_smul]
    have hm : M.charmatrix = Matrix.scalar n (X : K[X]) - M.map C := rfl
    rw [hm, hc.mul_geom_sum₂]
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, smul_sub]
    simp [Matrix.map_mul, Matrix.map_pow, Algebra.algebraMap_eq_smul_one, Matrix.smul_eq_diagonal_mul]
    rw [Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
    rfl

private theorem charpoly_dvd_pow_card_of_aeval_eq_zero {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (g : K[X]) (hg : aeval M g = 0) : M.charpoly ∣ g ^ Fintype.card n := by
  obtain ⟨Q, hQ⟩ := scalar_sub_aeval_eq_charmatrix_mul_key M g
  rw [hg, Matrix.map_zero _ (map_zero C), sub_zero] at hQ
  refine ⟨Q.det, ?_⟩
  rw [Matrix.charpoly, ← Matrix.det_mul, ← hQ]
  simp [Matrix.scalar_apply, Matrix.det_diagonal]

private theorem coe_aeval_restrict_apply₃ {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (P : Module.End R W) (M0 : Submodule R W) (h0 : ∀ x ∈ M0, P x ∈ M0) (g : R[X]) (y : M0) :
    ((aeval (P.restrict h0) g y : M0) : W) = aeval P g (y : W) := by
  have hp : ∀ (k : ℕ) (y : M0), (((P.restrict h0 ^ k) y : M0) : W) = (P ^ k) (y : W) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  induction g using Polynomial.induction_on' with
  | add p q hp' hq' => simp [map_add, hp', hq']
  | monomial k c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      Submodule.coe_smul, hp]

theorem sideLin_holds : CharpolyRestrictionDivisibility := by
  intro l _ W _ _ P M0 MS h0 d₀ bs hinj N q hres A E d hA hEd hAd
  have : Module.Finite (ZMod l) M0 := Module.Finite.of_basis bs
  set Mf := LinearMap.toMatrix bs bs (P.restrict h0) with hMf
  have hAlg : LinearMap.toMatrixAlgEquiv bs (P.restrict h0) = Mf := by
    ext i j
    rw [LinearMap.toMatrixAlgEquiv_apply, hMf, LinearMap.toMatrix_apply]
  have hev : ∀ g : (ZMod l)[X], aeval Mf g =
      LinearMap.toMatrixAlgEquiv bs (aeval (P.restrict h0) g) := by
    intro g
    rw [← hAlg]
    exact Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv bs).toAlgHom _ g
  have hdet : Mf.det ≠ 0 := by
    rw [hMf, LinearMap.det_toMatrix]
    have hu : IsUnit (P.restrict h0) := by
      rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      apply Subtype.ext
      exact hinj y y.2 (by simpa using congrArg Subtype.val hy)
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero
  have hc0 : Mf.charpoly.coeff 0 ≠ 0 := by
    intro h; apply hdet; rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero]
  have htr : Mf.charpoly.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr hc0)
  have hdeg0 : Mf.charpoly.natDegree = d₀ := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hrevdeg : Mf.charpolyRev.natDegree = d₀ := by
    rw [← Matrix.reverse_charpoly, reverse_natDegree, htr, hdeg0, Nat.sub_zero]
  have hrr : Mf.charpolyRev.reverse = Mf.charpoly := by
    rw [← Matrix.reverse_charpoly]
    show reflect (Mf.charpoly.reverse.natDegree) (reflect Mf.charpoly.natDegree Mf.charpoly) = _
    rw [reverse_natDegree, htr, Nat.sub_zero, reflect_reflect]
  have hAr : A.reverse = Mf.charpoly * E.reverse := by rw [hA, reverse_mul_of_domain, hrr]
  have hCH : aeval (P.restrict h0) Mf.charpoly = 0 := by
    rw [hMf, LinearMap.charpoly_toMatrix]; exact LinearMap.aeval_self_charpoly _
  refine ⟨fun x hx => ?_, fun B' hB' => ?_⟩
  · rw [hAr, mul_assoc, aeval_mul, Module.End.mul_apply, aeval_mul, Module.End.mul_apply]
    calc _ = ((aeval (P.restrict h0) Mf.charpoly
          (aeval (P.restrict h0) E.reverse ⟨_, hres x hx⟩) : M0) : W) := by
            rw [coe_aeval_restrict_apply₃, coe_aeval_restrict_apply₃]
      _ = 0 := by rw [hCH]; rfl
  · have hB : aeval Mf B' = 0 := by
      have h1 : aeval (P.restrict h0) B' = 0 := by
        ext y
        rw [coe_aeval_restrict_apply₃]
        exact hB' y y.2
      rw [hev, h1, map_zero]
    have hdvd := charpoly_dvd_pow_card_of_aeval_eq_zero Mf B' hB
    rw [Fintype.card_fin] at hdvd
    by_cases hE : E = 0
    · have h2 : (X ^ N - 1 : (ZMod l)[X]) ^ d = 0 := by
        rw [hE, reverse_zero] at hEd; exact zero_dvd_iff.1 hEd
      rw [mul_pow, h2, mul_zero]; exact dvd_zero _
    · have hd : d₀ ≤ d := by
        have hne : Mf.charpolyRev ≠ 0 := by
          rw [← Matrix.reverse_charpoly, Ne, reverse_eq_zero]; exact (Matrix.charpoly_monic Mf).ne_zero
        have h3 := natDegree_mul hne hE
        rw [← hA, hrevdeg] at h3
        omega
      rw [hAr, mul_pow, mul_pow]
      exact mul_dvd_mul ((hdvd.trans (pow_dvd_pow _ hd)).trans (dvd_mul_left _ _)) hEd

end LFunctionModPrime
end G
end PadicSections
