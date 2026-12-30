import Gln.GaussianModel.AllRanks.Families.Defs
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent Filter Function MvPolynomial TensorProduct

variable (V : Blocks)

theorem exists_point (K : Type) [OpField K] [Algebra ℚ K] : ∃ f : MvPolynomial V.ι ℚ →+* Scalar (UltraPower K (hyperfilter ℕ)), Injective f := by
  have : Countable (MvPolynomial V.ι ℚ) := (basisMonomials V.ι ℚ).repr.injective.countable
  obtain ⟨p, onto⟩ := exists_surjective_nat (nonZeroDivisors (MvPolynomial V.ι ℚ))
  choose a ne using fun n => not_forall.1 (mt MvPolynomial.funext (nonZeroDivisors.coe_ne_zero (∏ k ∈ .range n, p k)))
  refine ⟨((UltraPower.mk _).comp (RingHom.pi fun n => (algebraMap ℚ K).comp (eval (a n)))).codRestrict (lying _ ∅) fun _ =>
    UltraPower.lies_mk _ fun _ => .of_fixed fun g => (MulSemiringAction.toRingHom _ K g).map_rat_algebraMap _, (injective_iff_map_eq_zero _).2 fun q z => ?_⟩
  by_contra n
  obtain ⟨k, e⟩ := onto ⟨q, by simpa⟩
  obtain ⟨i, l, small⟩ := (((eventually_gt_atTop k).filter_mono Nat.hyperfilter_le_atTop).and
    (((UltraPower.mk_eq_zero _).1 (congrArg Subtype.val z)).norm.eventually_ne (by simp : ‖(0 : K)‖ ≠ 1))).exists
  simp only [Submonoid.coe_finsetProd, map_prod, map_zero, Finset.prod_eq_zero_iff] at ne
  exact small (isUnit_iff_rank.1 ((IsUnit.mk0 (eval (a i) q) fun h => ne i ⟨k, by simpa, by rwa [e]⟩).map (algebraMap ℚ K)))

theorem exists_points {k : Type} [Field k] {f : MvPolynomial V.ι ℚ →+* k} (inj : Injective f) {M : Type} [AddCommGroup M] [Module k M] [Module ℚ M]
    (Φ : (V.K →+* k) → M ⊗[ℚ] V.K →+ M) (val : ∀ y x r, Φ y (x ⊗ₜ r) = y r • x) {z} (zero : ∀ y, Φ y z = 0) : z = 0 := by
  classical
  obtain ⟨q, w, ne, rfl⟩ : ∃ (q : V.K) (w : M ⊗[ℚ] MvPolynomial V.ι ℚ), q ≠ 0 ∧
      (LinearMap.mulLeft ℚ q ∘ₗ (algebraMap (MvPolynomial V.ι ℚ) V.K).toRatAlgHom.toLinearMap).lTensor M w = z := by
    obtain ⟨s, rfl⟩ := exists_finset z
    obtain ⟨q, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (MvPolynomial V.ι ℚ)) s Prod.snd
    choose! p e using h
    have ne : algebraMap _ V.K q.1 ≠ 0 := by simp
    exact ⟨_, ∑ i ∈ s, i.1 ⊗ₜ p i, inv_ne_zero ne, (map_sum ..).trans (Finset.sum_congr rfl fun i m => by simp [e i m, Algebra.smul_def])⟩
  obtain ⟨c, rfl⟩ := eq_repr_basis_right (basisMonomials V.ι ℚ) w
  suffices c = 0 by simp [this]
  refine Finsupp.ext fun d => (Module.forall_dual_apply_eq_zero_iff k _).1 fun ℓ => ?_
  suffices (c.sum fun d x => monomial d (ℓ x)) = 0 by by_cases n : c d = 0; simp [n]; simpa [Finsupp.sum, coeff_sum, n] using congr(($this).coeff d)
  refine funext_set (fun i => .range fun t : ℚ => f (X i + C t)) (fun i => Set.infinite_range_of_injective fun _ _ e => by simpa using inj e) fun x m => ?_
  choose t e using fun i => m i trivial
  have shift : LeftInverse (aeval fun i => X i - C (t i)) (aeval (R := ℚ) fun i => X i + C (t i)) := fun p => by induction p using MvPolynomial.induction_on <;> simp_all
  obtain ⟨y, hy⟩ : ∃ y : V.K →+* k, ∀ p, y (algebraMap _ _ p) = f (aeval (R := ℚ) (fun i => X i + C (t i)) p) :=
    have i : Injective (f.comp (aeval (R := ℚ) fun i => X i + C (t i)).toRingHom) := inj.comp shift.injective
    ⟨IsFractionRing.lift i, IsFractionRing.lift_algebraMap i⟩
  refine mul_left_cancel₀ ((map_ne_zero y).2 ne) (.trans ?_ ((congrArg ℓ (zero y)).trans (by simp)))
  simp only [Finsupp.sum, map_sum, Finset.mul_sum]; congr! 1
  simp [val, hy, eval_monomial, aeval_monomial, ← e, -aeval_eq_bind₁]; ring

end Grand.Lift
