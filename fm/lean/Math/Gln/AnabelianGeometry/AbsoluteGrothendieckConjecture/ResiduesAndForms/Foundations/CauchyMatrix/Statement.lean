import Mathlib

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Cauchy

open Function

def cauchyMat {F : Type*} [Field F] {r : ℕ} (a c : Fin r → F) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i l => (a i - c l)⁻¹

def cauchyMat_det_ne_zero : Prop :=
  ∀ {F : Type*} [Field F] {r : ℕ} (a c : Fin r → F) (ha : Injective a) (hc : Injective c) (hac : ∀ i l, a i ≠ c l),
    (cauchyMat a c).det ≠ 0

def linearIndependent_of_cauchy_pairing : Prop :=
  ∀ {F N : Type*} [Field F] [AddCommGroup N] [Module F N] {r : ℕ} (a c β : Fin r → F) (ha : Injective a) (hc : Injective c) (hac : ∀ i l, a i ≠ c l) (hβ : ∀ i, β i ≠ 0) (v : Fin r → N) (φ : Fin r → Module.Dual F N) (hφ : ∀ i l, φ l (v i) = (a i - c l)⁻¹ * β i),
    LinearIndependent F v

def linearIndependent_of_eval : Prop :=
  ∀ {R F M N : Type*} [CommRing R] [Field F] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module F N] {r : ℕ} (ev : R →+* F) (X : R) (hker : ∀ f : R, ev f = 0 → ∃ g, f = X * g) (hkrull : ∀ f : R, f ≠ 0 → ∃ k : ℕ, ¬ X ^ k ∣ f) (htf : ∀ m : M, X • m = 0 → m = 0) (val : M →ₛₗ[ev] N) (w : Fin r → M) (hv : LinearIndependent F fun i => val (w i)),
    LinearIndependent R w

def lemmaI_core : Prop :=
  ∀ {R F M N : Type*} [CommRing R] [Field F] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module F N] {r : ℕ} (ev : R →+* F) (X : R) (hker : ∀ f : R, ev f = 0 → ∃ g, f = X * g) (hkrull : ∀ f : R, f ≠ 0 → ∃ k : ℕ, ¬ X ^ k ∣ f) (htf : ∀ m : M, X • m = 0 → m = 0) (val : M →ₛₗ[ev] N) (w : Fin r → M) (a c β : Fin r → F) (ha : Injective a) (hc : Injective c) (hac : ∀ i l, a i ≠ c l) (hβ : ∀ i, β i ≠ 0) (φ : Fin r → Module.Dual F N) (hφ : ∀ i l, φ l (val (w i)) = (a i - c l)⁻¹ * β i),
    LinearIndependent R w

def lemmaI_core_witness : Prop :=
  let a : Fin 2 → ℚ := ![0, 1]
    let c : Fin 2 → ℚ := ![2, 3]
    let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0
    Injective a ∧ Injective c ∧ (∀ i l, a i ≠ c l) ∧
    (∀ f : Polynomial ℚ, ev f = 0 → ∃ g, f = Polynomial.X * g) ∧
    (∀ f : Polynomial ℚ, f ≠ 0 → ∃ k : ℕ, ¬ (Polynomial.X : Polynomial ℚ) ^ k ∣ f) ∧
    (∀ m : Fin 2 → Polynomial ℚ, (Polynomial.X : Polynomial ℚ) • m = 0 → m = 0) ∧
    ∃ (val : (Fin 2 → Polynomial ℚ) →ₛₗ[ev] (Fin 2 → ℚ)) (φ : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)),
      ∀ i l, φ l (val (Pi.single i 1)) = (a i - c l)⁻¹ * 1

end AbsoluteGrothendieck.ResiduesAndForms.C.Cauchy
