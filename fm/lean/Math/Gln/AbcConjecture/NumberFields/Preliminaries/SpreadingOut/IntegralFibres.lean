module
public import Gln.AbcConjecture.NumberFields.Preliminaries.SpreadingOut.GenericIntegral
public import Gln.AbcConjecture.NumberFields.Preliminaries.SpreadingOut.NoetherianInduction
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

open TensorProduct

namespace SmoothFamily

universe w

private theorem countable_of_finiteType (A B : Type*) [CommRing A] [Countable A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] : Countable B := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  have : Countable (MvPolynomial (Fin n) A) :=
    (AddMonoidAlgebra.coeff_injective (R := A) (M := Fin n →₀ ℕ)).countable
  exact hf.countable

private theorem isDomain_of_isDomain_quotient {B R k : Type*} [CommRing B] [CommRing R]
    [Algebra B R] [CommRing k] [Algebra B k] (q : Ideal B) [Algebra (B ⧸ q) k]
    [IsScalarTower B (B ⧸ q) k] [IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R))] :
    IsDomain (k ⊗[B] R) :=
  MulEquiv.isDomain _ (Algebra.TensorProduct.cancelBaseChange B (B ⧸ q) k k R).symm.toMulEquiv

private theorem isDomain_quotient_of_isDomain {B R k : Type*} [CommRing B] [CommRing R]
    [Algebra B R] [CommRing k] [Algebra B k] (q : Ideal B) [Algebra (B ⧸ q) k]
    [IsScalarTower B (B ⧸ q) k] [IsDomain (k ⊗[B] R)] :
    IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R)) :=
  MulEquiv.isDomain _ (Algebra.TensorProduct.cancelBaseChange B (B ⧸ q) k k R).toMulEquiv

theorem exists_forall_isDomain_fibre (A B R Ω : Type*) [CommRing A] [CharZero A] [Countable A]
    [IsNoetherianRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] [CommRing R]
    [Algebra B R] [Algebra.FiniteType B R] [Field Ω] [IsAlgClosed Ω] [Uncountable Ω] [Algebra A Ω]
    [FaithfulSMul A Ω]
    (h : ∀ [Algebra B Ω] [IsScalarTower A B Ω], IsDomain (Ω ⊗[B] R)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra B k],
      algebraMap B k (algebraMap A B a) ≠ 0 → IsDomain (k ⊗[B] R) := by
  have : IsDomain A :=
    (FaithfulSMul.algebraMap_injective A Ω).isDomain (algebraMap A Ω)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : Countable B := countable_of_finiteType A B
  obtain ⟨a, ha0, ha⟩ := exists_forall_prime_of_generic (A := A) (B := B)
    (fun q ↦ ∀ (k : Type w) [Field k] [Algebra B k], RingHom.ker (algebraMap B k) = q →
      IsDomain (k ⊗[B] R)) (by
    intro q hq hq0
    have := hq
    obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq Ω q hq0
    have hφq : ∀ x ∈ q, φ.toRingHom x = 0 := fun x hx ↦ by
      rw [← RingHom.mem_ker]
      exact hφ.ge hx
    let : Algebra B Ω := φ.toRingHom.toAlgebra
    have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    have : IsDomain (Ω ⊗[B] R) := h
    let : Algebra (B ⧸ q) Ω := (Ideal.Quotient.lift q φ.toRingHom hφq).toAlgebra
    have : IsScalarTower B (B ⧸ q) Ω :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (Ideal.Quotient.lift_mk q φ.toRingHom hφq).symm
    have : FaithfulSMul (B ⧸ q) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2
      (RingHom.lift_injective_of_ker_le_ideal q hφq hφ.le)
    have : CharZero (B ⧸ q) := charZero_of_injective_algebraMap (R := A) (by
      refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      rw [IsScalarTower.algebraMap_apply A B (B ⧸ q), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hq0] at hx
      exact hx)
    have := isDomain_quotient_of_isDomain (R := R) (k := Ω) q
    have key : ∃ c : B ⧸ q, c ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra (B ⧸ q) k],
        algebraMap (B ⧸ q) k c ≠ 0 → IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R)) :=
      exists_forall_isDomain_tensorProduct (B ⧸ q) ((B ⧸ q) ⊗[B] R) Ω
    obtain ⟨c, hc0, hc⟩ := key
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨b, fun hb ↦ hc0 (Ideal.Quotient.eq_zero_iff_mem.2 hb),
      fun q' _ hqq' hbq' k _ _ hk ↦ ?_⟩
    have hkq : ∀ x ∈ q, algebraMap B k x = 0 := fun x hx ↦ by
      rw [← RingHom.mem_ker, hk]
      exact hqq' hx
    let : Algebra (B ⧸ q) k := (Ideal.Quotient.lift q (algebraMap B k) hkq).toAlgebra
    have : IsScalarTower B (B ⧸ q) k :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (Ideal.Quotient.lift_mk q _ hkq).symm
    have := hc k (by
      rw [RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk, Ne, ← RingHom.mem_ker, hk]
      exact hbq')
    exact isDomain_of_isDomain_quotient q)
  refine ⟨a, ha0, fun k _ _ hk ↦ ?_⟩
  exact ha (RingHom.ker (algebraMap B k)) (RingHom.ker_isPrime _)
    (fun hmem ↦ hk (RingHom.mem_ker.1 hmem)) k rfl

end SmoothFamily
