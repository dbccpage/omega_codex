import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.ValuesOnCover

namespace PadicSections
namespace G
namespace KummerGeneratorNorm

open B V K UnramifiedGaloisCover

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem zpow_y (τ : F' ≃ₐ[F] F') {ζ : k} (hζ0 : ζ ≠ 0) {y : F'}
    (hsi : τ y = algebraMap k F' ζ * y) (m : ℤ) : (τ ^ m) y = algebraMap k F' (ζ ^ m) * y := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, AlgEquiv.mul_apply, hsi, map_mul, ClPerf_keep (k := k), ih,
      zpow_add_one₀ hζ0, map_mul]
    ring
  | pred m ih =>
    have h1 : (τ ^ (-(m : ℤ) - 1)) (τ y) = (τ ^ (-(m : ℤ))) y := by
      rw [← AlgEquiv.mul_apply, ← zpow_add_one, sub_add_cancel]
    rw [hsi, map_mul, ClPerf_keep (k := k), ih] at h1
    have hz : algebraMap k F' ζ ≠ 0 := (map_ne_zero _).2 hζ0
    have h2 : (τ ^ (-(m : ℤ) - 1)) y = algebraMap k F' ζ⁻¹ * (algebraMap k F' (ζ ^ (-(m : ℤ))) * y) := by
      rw [← h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ0, map_one, one_mul]
    rw [h2, ← mul_assoc, ← map_mul, zpow_sub_one₀ hζ0, mul_comm ζ⁻¹]

theorem exists_norm_kummer_generator_eq_mul_pow_card [FiniteDimensional F F'] (τ : F' ≃ₐ[F] F') (hgen : ∀ σ, σ ∈ Subgroup.zpowers τ)
    {ζ : k} (hζ0 : ζ ≠ 0) {y : F'} (hsi : τ y = algebraMap k F' ζ * y) :
    ∃ c : k, c ≠ 0 ∧ ConjugateProduct F y = algebraMap k F' c * y ^ Nat.card (F' ≃ₐ[F] F') := by
  classical
  have hj : ∀ σ : F' ≃ₐ[F] F', ∃ m : ℤ, τ ^ m = σ := fun σ => Subgroup.mem_zpowers_iff.1 (hgen σ)
  choose j hj using hj
  refine ⟨∏ σ : F' ≃ₐ[F] F', ζ ^ j σ, Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ hζ0, ?_⟩
  rw [ConjugateProduct, finprod_eq_prod_of_fintype, Nat.card_eq_fintype_card, map_prod, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro σ _
  conv_lhs => rw [← hj σ]
  exact zpow_y τ hζ0 hsi (j σ)

theorem prod_zpow_sum {ι : Type} (s : Finset ι) (a : k) (ha : a ≠ 0) (m : ι → ℤ) :
    ∏ i ∈ s, a ^ m i = a ^ (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ha]

theorem pushP (hD1 : ∀ V : HPlace k F', V.deg = 1) (τ : F' ≃ₐ[F] F') {ζ : k} (hζ0 : ζ ≠ 0)
    {y : F'} (hsi : τ y = algebraMap k F' ζ * y) (M : HDiv k F')
    (hu : ∀ V ∈ M.support, V.1.valuation y = 1) :
    ValueProdOnDivisor y (HDiv.push (ConstantPreservingAut₄ (k := k) τ) M) = ζ ^ (-HDiv.deg M) * ValueProdOnDivisor y M := by
  rw [valueProdOnDivisor_push]
  have hv : ∀ V ∈ M.support, UnitValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) τ) V) y =
      ζ⁻¹ * UnitValueAtPlace V y := fun V hV =>
    unitValueAtPlace_eq_of_value (UnramifiedCoverValues.isVal_push_kummerGenerator τ hζ0 hsi V _ (isValue_unitValueAtPlace V (hD1 V) (hu V hV)))
      (mul_ne_zero (inv_ne_zero hζ0) (unitValueAtPlace_ne_zero V y))
  have hdeg : HDiv.deg M = ∑ V ∈ M.support, M V := by
    unfold HDiv.deg Finsupp.sum
    simp [hD1]
  rw [Finsupp.prod_congr (g2 := fun V m => ζ⁻¹ ^ m * UnitValueAtPlace V y ^ m)
    (fun V hV => by rw [hv V hV, mul_zpow]), Finsupp.prod_mul, ValueProdOnDivisor]
  congr 1
  unfold Finsupp.prod
  rw [prod_zpow_sum _ _ (inv_ne_zero hζ0), hdeg, inv_zpow']

end KummerGeneratorNorm
end G
end PadicSections
