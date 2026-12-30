import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.ConjugateRoots
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.PolynomialCharacter
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.FiniteSubfield

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace KloostermanRootSum

variable {F : Type} [Field F] [Fintype F]

lemma frob_add (i : ℕ) (a b : AlgebraicClosure F) :
    (a + b) ^ (Fintype.card F ^ i) = a ^ (Fintype.card F ^ i) + b ^ (Fintype.card F ^ i) := by
  rw [← FrobeniusOrbitRoots.pow_apply, ← FrobeniusOrbitRoots.pow_apply, ← FrobeniusOrbitRoots.pow_apply, map_add]

lemma frob_mul (i : ℕ) (a b : AlgebraicClosure F) :
    (a * b) ^ (Fintype.card F ^ i) = a ^ (Fintype.card F ^ i) * b ^ (Fintype.card F ^ i) :=
  mul_pow _ _ _

lemma frob_alg (i : ℕ) (a : F) :
    (algebraMap F (AlgebraicClosure F) a) ^ (Fintype.card F ^ i) = algebraMap F _ a := by
  rw [← FrobeniusOrbitRoots.pow_apply, AlgHom.commutes]

lemma psi_nsmul {ψ : F → AlgebraicClosure ℚ} (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (k : ℕ) (v : F) : ψ (k • v) = ψ v ^ k := by
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [succ_nsmul, hadd, ih, pow_succ]

lemma chi_pow {χ : F → AlgebraicClosure ℚ} (c1 : χ 1 = 1) (cmul : ∀ a b, χ (a * b) = χ a * χ b)
    (k : ℕ) (v : F) : χ (v ^ k) = χ v ^ k := by
  induction k with
  | zero => simp [c1]
  | succ k ih => rw [pow_succ, cmul, ih, pow_succ]

theorem val {ψ χ : F → AlgebraicClosure ℚ} (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (c0 : χ 0 = 0) (c1 : χ 1 = 1) (cmul : ∀ a b, χ (a * b) = χ a * χ b) (t : F) (m : ℕ)
    (hm : 1 ≤ m) (x : AlgebraicClosure F) (hd : (minpoly F x).natDegree ∣ m) :
    ψ (PreimageInBaseField (FrobeniusOrbitTrace F m (x + algebraMap F _ t * x⁻¹))) * χ (PreimageInBaseField (FrobeniusOrbitNorm F m x)) =
      KloostermanPolyCharacter ψ χ t (minpoly F x) ^ (m / (minpoly F x).natDegree) := by
  set d := (minpoly F x).natDegree with hdd
  have hdpos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := F) x)
  obtain ⟨k, rfl⟩ := hd
  have hk : d * k / d = k := Nat.mul_div_cancel_left k hdpos
  rw [hk]
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hm
    · exact h
  have hper : ∀ j i, x ^ (Fintype.card F ^ (d * j + i)) = x ^ (Fintype.card F ^ i) :=
    fun j i => FrobeniusOrbitRoots.periodic x j i
  have hN : FrobeniusOrbitNorm F (d * k) x =
      algebraMap F _ (((-1) ^ d * (minpoly F x).coeff 0) ^ k) := by
    unfold FrobeniusOrbitNorm
    rw [RootProductPeriodSum.prod_period _ d hper k, RootProductPeriodSum.roots_prod, ← hdd]
    simp
  rw [hN, BaseFieldPreimage.down_map, chi_pow c1 cmul]
  unfold KloostermanPolyCharacter
  rw [← hdd, if_pos (show 1 ≤ d from hdpos), mul_pow]
  by_cases hx : x = 0
  · have hc : (minpoly F x).coeff 0 = 0 := by
      have hp := RootProductPeriodSum.roots_prod x
      rw [Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hdpos) (by simp [hx])] at hp
      have : algebraMap F (AlgebraicClosure F) ((minpoly F x).coeff 0) = 0 := by
        have h1 : ((-1 : AlgebraicClosure F) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp hp.symm).resolve_left h1
      exact (map_eq_zero_iff _ (algebraMap F _).injective).mp this
    rw [hc, mul_zero, c0, zero_pow (by omega), mul_zero, mul_zero]
  congr 1
  have hT : FrobeniusOrbitTrace F (d * k) (x + algebraMap F _ t * x⁻¹) =
      algebraMap F _ (k • (-(minpoly F x).coeff (d - 1) -
        t * ((minpoly F x).coeff 1 / (minpoly F x).coeff 0))) := by
    unfold FrobeniusOrbitTrace
    have hg : ∀ j i, (x + algebraMap F _ t * x⁻¹) ^ (Fintype.card F ^ (d * j + i)) =
        (x + algebraMap F _ t * x⁻¹) ^ (Fintype.card F ^ i) := by
      intro j i
      rw [frob_add, frob_add, frob_mul, frob_mul, inv_pow, inv_pow, hper, frob_alg, frob_alg]
    rw [RootProductPeriodSum.sum_period _ d hg k]
    have hs : ∑ i ∈ Finset.range d, (x + algebraMap F _ t * x⁻¹) ^ (Fintype.card F ^ i) =
        ∑ i ∈ Finset.range d, x ^ (Fintype.card F ^ i) +
          algebraMap F _ t * ∑ i ∈ Finset.range d, (x ^ (Fintype.card F ^ i))⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [frob_add, frob_mul, frob_alg, inv_pow]
    rw [hs, RootProductPeriodSum.roots_sum, RootProductPeriodSum.roots_inv x hx,
      nextCoeff_of_natDegree_pos hdpos]
    simp only [map_nsmul, map_sub, map_neg, map_mul, map_div₀]
    ring
  rw [hT, BaseFieldPreimage.down_map, psi_nsmul h0 hadd]

open Classical in
theorem roots_sum {ψ χ : F → AlgebraicClosure ℚ} (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (c0 : χ 0 = 0) (c1 : χ 1 = 1) (cmul : ∀ a b, χ (a * b) = χ a * χ b) (t : F) (m : ℕ)
    (hm : 1 ≤ m) (P : MonicIrreduciblePoly F) (hd : P.1.natDegree ∣ m) :
    ∑ x ∈ (P.1.map (algebraMap F (AlgebraicClosure F))).roots.toFinset,
        ψ (PreimageInBaseField (FrobeniusOrbitTrace F m (x + algebraMap F _ t * x⁻¹))) * χ (PreimageInBaseField (FrobeniusOrbitNorm F m x)) =
      (P.1.natDegree : AlgebraicClosure ℚ) * KloostermanPolyCharacter ψ χ t P.1 ^ (m / P.1.natDegree) := by
  have hne : P.1.map (algebraMap F (AlgebraicClosure F)) ≠ 0 := (P.2.1.map _).ne_zero
  have each : ∀ x ∈ (P.1.map (algebraMap F (AlgebraicClosure F))).roots.toFinset,
      P.1 = minpoly F x := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_map, ← aeval_def] at hx
    exact minpoly.eq_of_irreducible_of_monic P.2.2 hx P.2.1
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [val h0 hadd c0 c1 cmul t m hm x (each x hx ▸ hd), ← each x hx])]
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hsep : (P.1.map (algebraMap F (AlgebraicClosure F))).Separable :=
    (PerfectField.separable_of_irreducible P.2.2).map
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
    natDegree_map]

end KloostermanRootSum
end G
end PadicSections
