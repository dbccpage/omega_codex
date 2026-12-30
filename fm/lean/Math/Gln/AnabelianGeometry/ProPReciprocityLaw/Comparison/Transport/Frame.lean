import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Base
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Symplectic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open Matrix MumfordTateTateForms.LG Family Holomorphic

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} (hΦ : Φ.Fam l) {y z : Fin n → ℂ}

theorem per_castAdd (k : Fin g) (j) : 2 * Real.pi * Complex.I * Φ.per y (k.castAdd g) j = Φ.P y k j := by
  simp only [Raw.per, Matrix.smul_apply, of_apply, smul_eq_mul,
    mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]
  exact congrFun (Fin.append_left (α := Fin (g + g) → ℂ) (Φ.P y) (Φ.η y) k) j

theorem per_natAdd (k : Fin g) (j) : 2 * Real.pi * Complex.I * Φ.per y (k.natAdd g) j = Φ.η y k j := by
  simp only [Raw.per, Matrix.smul_apply, of_apply, smul_eq_mul,
    mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]
  exact congrFun (Fin.append_right (α := Fin (g + g) → ℂ) (Φ.P y) (Φ.η y) k) j

include hΦ in
theorem legendre (hE : Φ.E = riemannForm ℤ g) (hy : y ∈ Φ.T) :
    letI M := (2 * Real.pi * Complex.I : ℂ) • Φ.per y
    Mᵀ * riemannForm ℂ g * M = (2 * Real.pi * Complex.I : ℂ) • riemannForm ℂ g := by
  obtain ⟨Θ, -, e, hP, hη, -⟩ := hΦ.klein y hy
  ext i j
  have := Θ.leg (Pi.single i 1) (Pi.single j 1)
  rw [e, hE, hP, hη, show MumfordTateTateForms.IntMatrixBilinearForm (riemannForm ℤ g) (Pi.single i 1) (Pi.single j 1) = riemannForm ℂ g i j by
    simp [MumfordTateTateForms.IntMatrixBilinearForm, Pi.single_apply, intCast_riemannForm]] at this
  rw [Matrix.mul_assoc, mul_apply, Fin.sum_univ_add]
  simp only [riemannForm_mul_castAdd, riemannForm_mul_natAdd, transpose_apply, Matrix.smul_apply,
    smul_eq_mul, per_castAdd, per_natAdd, ← this]
  simp [dotProduct, mul_comm, sub_eq_add_neg]

def frame (z : Fin n → ℂ) : Mx g (Holomorphic hΦ) :=
  (Matrix.of fun i j => Holomorphic.of hΦ _ (hΦ.an.2.1 i j)) * (Φ.per z)⁻¹.map (const hΦ)

theorem map_frame (y : Φ.T) : (frame hΦ z).map (value hΦ y) = Φ.per y * (Φ.per z)⁻¹ := by
  rw [frame, Matrix.map_mul]
  rfl

theorem map_frame_self (hz : z ∈ Φ.T) : (frame hΦ z).map (value hΦ ⟨z, hz⟩) = 1 :=
  (map_frame hΦ _).trans (mul_nonsing_inv _ (per_det hΦ hz).isUnit)

theorem taylor_frame (hz : z ∈ Φ.T) (i j) :
    taylor hΦ ⟨z, hz⟩ (frame hΦ z i j) = Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j :=
  taylor_eq (F := fun y => (Φ.per y * (Φ.per z)⁻¹) i j) (fun y => congrFun₂ (map_frame hΦ y) i j) _

theorem frame_symplectic (hE : Φ.E = riemannForm ℤ g) (hz : z ∈ Φ.T) :
    (frame hΦ z)ᵀ * riemannForm _ g * frame hΦ z = riemannForm _ g := by
  suffices ∀ y, ((frame hΦ z)ᵀ * riemannForm _ g * frame hΦ z).map (value hΦ y) =
      (riemannForm _ g).map (value hΦ y) from
    Matrix.ext fun i j => ext_value fun y => congrFun₂ (this y) i j
  intro y
  have e := (legendre hΦ hE y.2).trans (legendre hΦ hE hz).symm
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_right_inj Complex.two_pi_I_ne_zero] at e
  simp only [Matrix.map_mul, transpose_map, map_frame, map_riemannForm]
  trans (Φ.per z * (Φ.per z)⁻¹)ᵀ * riemannForm ℂ g * (Φ.per z * (Φ.per z)⁻¹)
  · simpa only [transpose_mul, Matrix.mul_assoc] using congrArg ((Φ.per z)⁻¹ᵀ * · * (Φ.per z)⁻¹) e
  · simp [mul_nonsing_inv _ (per_det hΦ hz).isUnit]

def connection (ν : Fin n) : Mx g Φ.Reg := (hΦ.conn ν).choose

theorem partialDeriv_periodMatrix_entry (ν : Fin n) (hy : y ∈ Φ.T) (i j) :
    MumfordTateTateForms.partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (connection hΦ ν i s).1 y * Φ.per y s j :=
  (hΦ.conn ν).choose_spec y hy i j

theorem deriv_frame [FiniteDimensional ℚ K₀] (ν : Fin n) :
    (frame hΦ z).map (Holomorphic.deriv hΦ ν) = (connection hΦ ν).map (ofReg hΦ) * frame hΦ z := by
  have : ((Φ.per z)⁻¹.map (const hΦ)).map (Holomorphic.deriv hΦ ν) = 0 :=
    Matrix.ext fun _ _ => Holomorphic.deriv_const ..
  rw [frame, map_derivation_mul, this, Matrix.mul_zero, zero_add, ← Matrix.mul_assoc]
  refine congrArg (· * _) (Matrix.ext fun i j => ext_value fun y => ?_)
  refine (value_deriv (F := (Φ.per · i j)) (value_of · (hΦ.an.2.1 i j)) ν y).trans ?_
  simp [partialDeriv_periodMatrix_entry hΦ ν y.2, mul_apply]

end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
