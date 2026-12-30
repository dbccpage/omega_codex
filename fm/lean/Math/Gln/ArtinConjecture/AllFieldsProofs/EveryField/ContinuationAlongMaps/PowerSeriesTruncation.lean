import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open PowerSeries

variable {C : Type} [Field C]

theorem aeval_X_coe (P : Polynomial C) : Polynomial.aeval (X : C⟦X⟧) P = (P : C⟦X⟧) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.coe_monomial]
    ext i
    simp [PowerSeries.coeff_monomial, PowerSeries.coeff_X_pow]

theorem exists_pow_X_eq_zero {A : Type} [CommRing A] [Algebra C A] [Module.Finite C A] (q : C⟦X⟧ →ₐ[C] A) :
    ∃ k : ℕ, q (X ^ k) = 0 := by
  have hi : IsIntegral C (q X) := Algebra.IsIntegral.isIntegral _
  obtain ⟨Q, hPQ, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly C (q X)) (minpoly.ne_zero hi) 0
  refine ⟨Polynomial.rootMultiplicity 0 (minpoly C (q X)), ?_⟩
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h0
    apply hQ
    simpa using Polynomial.X_dvd_iff.2 h0
  have hu : IsUnit (Q : C⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact isUnit_iff_ne_zero.2 hQ0
  have e0 : q ((minpoly C (q X) : Polynomial C) : C⟦X⟧) = 0 := by
    rw [← aeval_X_coe, ← Polynomial.aeval_algHom_apply, minpoly.aeval]
  rw [hPQ] at e0
  simp only [map_zero, sub_zero, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow,
    ] at e0
  rw [map_pow]
  exact (hu.map q).mul_left_eq_zero.1 e0

def tr (n : ℕ) : C⟦X⟧ →ₗ[C] C⟦X⟧ where
  toFun φ := mk fun i => if i < n then coeff i φ else 0
  map_add' φ ψ := by ext i; simp only [coeff_mk, map_add]; split_ifs <;> simp
  map_smul' c φ := by ext i; simp only [coeff_mk, map_smul, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

theorem coeff_tr (n i : ℕ) (φ : C⟦X⟧) : coeff i (tr n φ) = if i < n then coeff i φ else 0 := by
  simp [tr]

theorem X_pow_dvd_sub_tr (n : ℕ) (φ : C⟦X⟧) : X ^ n ∣ φ - tr n φ := by
  rw [X_pow_dvd_iff]
  intro i hi
  simp [coeff_tr, hi]

theorem tr_eq_of_dvd {n : ℕ} {φ ψ : C⟦X⟧} (h : X ^ n ∣ φ - ψ) : tr n φ = tr n ψ := by
  ext i
  rw [coeff_tr, coeff_tr]
  split_ifs with hi
  · have := (X_pow_dvd_iff.1 h) i hi
    rwa [map_sub, sub_eq_zero] at this
  · rfl

section Trunc
variable {A : Type} [CommRing A] [Algebra C A] {n : ℕ} {q : C⟦X⟧ →ₐ[C] A} (qs : Function.Surjective q)
  (qk : ∀ y, q y = 0 ↔ X ^ n ∣ y)
include qk

theorem dvd_of_eq {y y' : C⟦X⟧} (e : q y = q y') : X ^ n ∣ y - y' := (qk _).1 (by rw [map_sub, e, sub_self])

theorem eq_of_dvd {y y' : C⟦X⟧} (e : X ^ n ∣ y - y') : q y = q y' := by
  rw [← sub_eq_zero, ← map_sub]; exact (qk _).2 e

include qs

def lift : A →ₗ[C] C⟦X⟧ where
  toFun z := tr n (Function.surjInv qs z)
  map_add' z z' := by
    rw [← map_add]
    apply tr_eq_of_dvd
    apply dvd_of_eq qk
    simp [Function.surjInv_eq qs]
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul]
    apply tr_eq_of_dvd
    apply dvd_of_eq qk
    simp [Function.surjInv_eq qs]

theorem q_lift (z : A) : q (lift qs qk z) = z := by
  change q (tr n (Function.surjInv qs z)) = z
  rw [eq_of_dvd qk (y := tr n _) (y' := Function.surjInv qs z) (dvd_sub_comm.1 (X_pow_dvd_sub_tr n _)),
    Function.surjInv_eq qs]

theorem lift_q (y : C⟦X⟧) : lift qs qk (q y) = tr n y := by
  change tr n (Function.surjInv qs (q y)) = tr n y
  exact tr_eq_of_dvd (dvd_of_eq qk (Function.surjInv_eq qs _))

theorem coeff_lift_of_le (z : A) {i : ℕ} (hi : n ≤ i) : coeff i (lift qs qk z) = 0 := by
  change coeff i (tr n _) = 0
  rw [coeff_tr, if_neg (by omega)]

def induced {A' : Type} [CommRing A'] [Algebra C A'] (q' : C⟦X⟧ →ₐ[C] A') (h' : q' (X ^ n) = 0) : A →ₐ[C] A' :=
  have key : ∀ y y', q y = q y' → q' y = q' y' := fun y y' e => by
    obtain ⟨t, ht⟩ := dvd_of_eq qk e
    rw [← sub_eq_zero, ← map_sub, ht, map_mul, h', zero_mul]
  { toFun := fun z => q' (Function.surjInv qs z)
    map_one' := by rw [← map_one q']; exact key _ _ (by rw [Function.surjInv_eq qs, map_one])
    map_mul' := fun z z' => by
      rw [← map_mul]; exact key _ _ (by rw [Function.surjInv_eq qs, map_mul, Function.surjInv_eq qs, Function.surjInv_eq qs])
    map_zero' := by rw [← map_zero q']; exact key _ _ (by rw [Function.surjInv_eq qs, map_zero])
    map_add' := fun z z' => by
      rw [← map_add]; exact key _ _ (by rw [Function.surjInv_eq qs, map_add, Function.surjInv_eq qs, Function.surjInv_eq qs])
    commutes' := fun c => by
      rw [← q'.commutes]; exact key _ _ (by rw [Function.surjInv_eq qs, q.commutes]) }

theorem induced_q {A' : Type} [CommRing A'] [Algebra C A'] (q' : C⟦X⟧ →ₐ[C] A') (h' : q' (X ^ n) = 0) (y : C⟦X⟧) :
    induced qs qk q' h' (q y) = q' y := by
  change q' (Function.surjInv qs (q y)) = q' y
  obtain ⟨t, ht⟩ := dvd_of_eq qk (Function.surjInv_eq qs (q y))
  rw [← sub_eq_zero, ← map_sub, ht, map_mul, h', zero_mul]

end Trunc

def dv (e : ℕ) : C⟦X⟧ →ₗ[C] C⟦X⟧ where
  toFun φ := mk fun i => coeff (i + e) φ
  map_add' φ ψ := by ext i; simp
  map_smul' c φ := by ext i; simp

theorem coeff_divXPow (e i : ℕ) (φ : C⟦X⟧) : coeff i (dv e φ) = coeff (i + e) φ := by
  simp [dv]

theorem dv_X_pow_mul_eq_self (e : ℕ) (φ : C⟦X⟧) : dv e (X ^ e * φ) = φ := by
  ext i
  rw [coeff_divXPow, add_comm, coeff_X_pow_mul']
  simp

theorem eq_X_pow_mul_divXPow {e : ℕ} {φ : C⟦X⟧} (h : ∀ i < e, coeff i φ = 0) : φ = X ^ e * dv e φ := by
  ext i
  rw [coeff_X_pow_mul']
  split_ifs with hi
  · rw [coeff_divXPow, Nat.sub_add_cancel hi]
  · exact h i (by omega)

theorem X_pow_dvd_divXPow {e n : ℕ} {φ : C⟦X⟧} (h : X ^ (n + e) ∣ φ) : X ^ n ∣ dv e φ := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  rw [coeff_divXPow]
  exact h _ (by omega)

end ArtinAllFieldsProofs.OverconvergentValueMap
