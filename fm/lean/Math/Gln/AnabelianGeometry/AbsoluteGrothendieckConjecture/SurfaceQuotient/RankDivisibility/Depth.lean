import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.Quotient

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open RingTheory.Sequence Submodule Function

variable {R : Type} [CommRing R] {K F C : Type} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
  [AddCommGroup C] [Module R C]

def isWeaklyRegularTake (xs : List R) (n : ℕ) (K : Type) [AddCommGroup K] [Module R K] : Prop :=
  ∀ (i : ℕ) (h : i < xs.length), i < n →
    IsSMulRegular (K ⧸ (Ideal.ofList (xs.take i) • ⊤ : Submodule R K)) xs[i]

theorem isWeaklyRegular_take_of_depth {xs : List R} {n i : ℕ} (h : isWeaklyRegularTake xs n K) (hi : i ≤ n) : IsWeaklyRegular K (xs.take i) := by
  refine ⟨fun j hj => ?_⟩
  have hj' : j < i ∧ j < xs.length := by simpa using hj
  have e : (xs.take i).take j = xs.take j := by rw [List.take_take, min_eq_left hj'.1.le]
  rw [e, List.getElem_take]
  exact h j hj'.2 (hj'.1.trans_le hi)

theorem mapQ_injective_of_exact_of_isWeaklyRegular {f : K →ₗ[R] F} {g : F →ₗ[R] C} (hf : Injective f) (hg : Surjective g) (h : Exact f g)
    {rs : List R} (hC : IsWeaklyRegular C rs) :
    Injective (mapQ _ _ f (smul_top_le_comap_smul_top (Ideal.ofList rs) f)) := by
  have h0 : Exact (0 : PUnit.{1} →ₗ[R] K) f := (LinearMap.exact_zero_iff_injective PUnit.{1} f).2 hf
  have h1 := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last h0 h hg hC
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (h1 x).1 hx
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Subsingleton.elim z 0, map_zero, map_zero]

theorem isWeaklyRegularTake_succ_of_exact {f : K →ₗ[R] F} {g : F →ₗ[R] C} (hf : Injective f) (hg : Surjective g) (h : Exact f g)
    {xs : List R} {n : ℕ} (hF : IsWeaklyRegular F xs) (hC : isWeaklyRegularTake xs n C) : isWeaklyRegularTake xs (n + 1) K := by
  intro i hi hn
  exact IsSMulRegular.of_injective _ (mapQ_injective_of_exact_of_isWeaklyRegular hf hg h (isWeaklyRegular_take_of_depth hC (Nat.lt_succ_iff.1 hn)))
    (hF.regular_mod_prev i hi)

theorem free_of_isWeaklyRegularTake_length [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R C] {xs : List R}
    (hm : Ideal.ofList xs = IsLocalRing.maximalIdeal R) (hC : isWeaklyRegularTake xs xs.length C) : Module.Free R C := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R C
  have hw := isWeaklyRegular_take_of_depth hC le_rfl
  rw [List.take_length] at hw
  have hex : Exact (LinearMap.ker g).subtype g := LinearMap.exact_subtype_ker_map g
  have hi := mapQ_injective_of_exact_of_isWeaklyRegular (Submodule.injective_subtype _) hg hex hw
  rw [hm] at hi
  refine Module.free_of_lTensor_residueField_injective _ _ hg hex ?_
  change Injective ((LinearMap.ker g).subtype.lTensor (R ⧸ IsLocalRing.maximalIdeal R))
  have key : (TensorProduct.quotTensorEquivQuotSMul (Fin n → R) (IsLocalRing.maximalIdeal R)).toLinearMap ∘ₗ
      (LinearMap.ker g).subtype.lTensor (R ⧸ IsLocalRing.maximalIdeal R) =
      mapQ _ _ _ (smul_top_le_comap_smul_top (IsLocalRing.maximalIdeal R) (LinearMap.ker g).subtype) ∘ₗ
      (TensorProduct.quotTensorEquivQuotSMul (LinearMap.ker g) (IsLocalRing.maximalIdeal R)).toLinearMap := by
    refine TensorProduct.ext' fun a x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp [TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
  have h2 : Injective ((TensorProduct.quotTensorEquivQuotSMul (Fin n → R) (IsLocalRing.maximalIdeal R)).toLinearMap ∘ₗ
      (LinearMap.ker g).subtype.lTensor (R ⧸ IsLocalRing.maximalIdeal R)) := by
    rw [key]
    exact hi.comp (LinearEquiv.injective _)
  rw [LinearMap.coe_comp] at h2
  exact Injective.of_comp h2

end AbsoluteGrothendieck.SurfaceGroupFreeCover
