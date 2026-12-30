module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace SmoothFamily

open MvPolynomial

section CoeffDerivation

variable {k P σ : Type*} [CommRing k] [CommRing P] [Algebra k P]

private noncomputable def coeffMap (D : Derivation k P P) (f : MvPolynomial σ P) :
    MvPolynomial σ P :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero f.coeff)

private theorem coeff_coeffMap (D : Derivation k P P) (f : MvPolynomial σ P) (m : σ →₀ ℕ) :
    (coeffMap D f).coeff m = D (f.coeff m) := rfl

private noncomputable def coeffDerivation (D : Derivation k P P) :
    Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
  Derivation.mk'
    { toFun := coeffMap D
      map_add' := fun f g => by ext m; simp [coeff_coeffMap]
      map_smul' := fun c f => by ext m; simp [coeff_coeffMap] }
    (fun f g => by
      classical
      ext m
      change (coeffMap D (f * g)).coeff m = (f * coeffMap D g + g * coeffMap D f).coeff m
      rw [mul_comm g, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_coeffMap, coeff_mul, coeff_mul, coeff_mul, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [coeff_coeffMap, smul_eq_mul, mul_comm])

private theorem coeff_coeffDerivation (D : Derivation k P P) (f : MvPolynomial σ P)
    (m : σ →₀ ℕ) : (coeffDerivation D f).coeff m = D (f.coeff m) := rfl

private theorem coeffDerivation_C (D : Derivation k P P) (p : P) :
    coeffDerivation (σ := σ) D (C p) = C (D p) := by
  classical
  ext m
  rw [coeff_coeffDerivation, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem coeffDerivation_X (D : Derivation k P P) (i : σ) :
    coeffDerivation D (X i : MvPolynomial σ P) = 0 := by
  classical
  ext m
  rw [coeff_coeffDerivation, coeff_X]
  split_ifs <;> simp

end CoeffDerivation

theorem exists_derivation_mvPolynomial_lift {k P C σ : Type*} [CommRing k] [CommRing P]
    [CommRing C] [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    (φ : MvPolynomial σ P →ₐ[P] C) (hφ : Function.Surjective φ)
    (D : Derivation k P P) (E : Derivation k C C)
    (hE : ∀ p, E (algebraMap P C p) = algebraMap P C (D p)) :
    ∃ E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P),
      (∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p)) ∧ ∀ s, φ (E' s) = E (φ s) := by
  let y : σ → MvPolynomial σ P := fun j => Function.surjInv hφ (E (φ (X j)))
  have hy : ∀ j, φ (y j) = E (φ (X j)) := fun j => Function.surjInv_eq hφ _
  let E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
    coeffDerivation D + (mkDerivation P y).restrictScalars k
  have hE'C : ∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p) := fun p => by
    simp [E', Derivation.restrictScalars_apply, coeffDerivation_C, derivation_C]
  have hE'X : ∀ j, E' (X j) = y j := fun j => by
    simp [E', Derivation.restrictScalars_apply, coeffDerivation_X, mkDerivation_X]
  have hφC : ∀ p, φ (MvPolynomial.C p) = algebraMap P C p := fun p => by
    rw [← algebraMap_eq, AlgHom.commutes]
  refine ⟨E', hE'C, fun s => ?_⟩
  induction s using MvPolynomial.induction_on with
  | C p => rw [hE'C, hφC, hφC, hE]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hE'X, hy, hf,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

end SmoothFamily
