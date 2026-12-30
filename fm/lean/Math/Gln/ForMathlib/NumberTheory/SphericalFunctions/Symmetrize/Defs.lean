import Gln.ForMathlib.NumberTheory.SphericalFunctions.Alternating

open Finset MvPolynomial

noncomputable section

namespace Science.SphericalFunctions

variable {A : Type*} [CommRing A] {n : ℕ}

def symmetrize (t : A) : MvPolynomial (Fin n) A →ₗ[A] MvPolynomial (Fin n) A where
  toFun f := (vdm_dvd_alt (f * kernel n t)).choose
  map_add' f g := isRegular_vdm.left <| by
    beta_reduce
    rw [mul_add, ← (vdm_dvd_alt _).choose_spec, ← (vdm_dvd_alt _).choose_spec,
      ← (vdm_dvd_alt _).choose_spec, add_mul, alt_add]
  map_smul' a f := isRegular_vdm.left <| by
    beta_reduce
    rw [RingHom.id_apply, mul_smul_comm, ← (vdm_dvd_alt _).choose_spec,
      ← (vdm_dvd_alt _).choose_spec, smul_eq_C_mul, smul_eq_C_mul, mul_assoc, alt_C_mul]

def symmetrizeSpan (t : A) (d : ℕ) (p : (Fin n → ℕ) → Prop) :
    Submodule A (MvPolynomial (Fin n) A) :=
  Submodule.span A ((fun κ => symmetrize t (∏ i, X i ^ κ i)) ''
    {κ | Antitone κ ∧ ∑ i, κ i = d ∧ p κ})

def symmetrizeLaurent (t : A) (m : Fin n → ℤ) (z : Fin n → Aˣ) : A :=
  ((∏ i, z i) ^ (-∑ i, |m i|) : Aˣ) *
    eval (fun i => (z i : A)) (symmetrize t (∏ i, X i ^ (m i + ∑ j, |m j|).toNat))

end Science.SphericalFunctions
