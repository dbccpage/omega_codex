import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem smul_coset_eq_self_iff_conj_mem {G : Type} [Group G] (Hs : Subgroup G) (z : G) (q : G ⧸ Hs) :
    z • q = q ↔ (Quotient.out q)⁻¹ * z * Quotient.out q ∈ Hs := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
  have : (z * Quotient.out q)⁻¹ * Quotient.out q = ((Quotient.out q)⁻¹ * z * Quotient.out q)⁻¹ := by
    group
  rw [smul_eq_mul, this, Subgroup.inv_mem_iff]

theorem eval_map_algEquiv_apply {R F A : Type} [CommRing R] [Field F] [Algebra R F] [Field A] [Algebra F A]
    [Algebra R A] [IsScalarTower R F A] (P : Polynomial R) (τ : A ≃ₐ[F] A) (a : A) :
    (P.map (algebraMap R A)).eval (τ a) = τ ((P.map (algebraMap R A)).eval a) := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap]
  exact Polynomial.aeval_algHom_apply (((τ : A →ₐ[F] A)).restrictScalars R) a P

theorem apply_algEquiv_fixed_iff_conj_fixed {F A : Type} [Field F] [Field A] [Algebra F A] (τ y : A ≃ₐ[F] A) (a : A) :
    y (τ a) = τ a ↔ (τ⁻¹ * y * τ) a = a := by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  constructor
  · intro h; rw [h, AlgEquiv.symm_apply_apply]
  · intro h; rw [← AlgEquiv.apply_symm_apply τ (y (τ a)), h]

theorem apply_conj_eq_of_conj_apply {F A : Type} [Field F] [Field A] [Algebra F A] (τ y : A ≃ₐ[F] A)
    (a c : A) (h : (τ⁻¹ * y * τ) a = c) : y (τ a) = τ c := by
  rw [← h, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
    AlgEquiv.apply_symm_apply]
