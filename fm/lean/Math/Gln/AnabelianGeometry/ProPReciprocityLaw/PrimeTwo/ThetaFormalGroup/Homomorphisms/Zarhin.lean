import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Squares
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Homomorphisms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Homs
open Matrix ProP.Family ProP.Family.Varieties
open ProP.Count (Mat)

variable {ι : ℂ ≃+* ℂ_[2]} {g g' : ℕ} {Ω : Mat g ℂ} {Ω' : Mat g' ℂ}
  {φ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ}

variable (φ) in
theorem supLE_pullback {C f} (h : SupLE ι C f) : SupLE ι C fun x => f (φ.map Int.cast *ᵥ x) := fun x => by
  simpa only [toComplex_mulVec] using h (φ.map Int.cast *ᵥ x)

variable (ι Ω) in
def unitForms : AddSubmonoid (Mat (g + g) ℤ) where
  carrier := {B | ∃ u ∈ thetaFunctions Ω B, SupLE ι 1 u ∧ u 0 = 1}
  zero_mem' := ⟨1, SetLike.one_mem_graded _, fun _ => by simp, rfl⟩
  add_mem' := fun ⟨_, hu, bu, u0⟩ ⟨_, hw, bw, w0⟩ =>
    ⟨_, SetLike.mul_mem_graded hu hw, bu.mul bw, by simp [u0, w0]⟩

theorem form_mem_riemannForm (M : Model ι Ω) (j) : M.form j ∈ thetaFunctions Ω (riemannForm ℤ g) :=
  one_smul ℕ (riemannForm ℤ g) ▸ M.form_mem j

theorem riemannForm_mem_unitForms (M : Model ι Ω) : riemannForm ℤ g ∈ unitForms ι Ω :=
  ⟨_, form_mem_riemannForm M none, M.parameters.integral _, M.form_origin _⟩

theorem pullback_mem_unitForms {B} (h : B ∈ unitForms ι Ω') (hφ : IsHom Ω Ω' φ) : φᵀ * B * φ ∈ unitForms ι Ω :=
  have ⟨_, hu, bu, u0⟩ := h
  ⟨_, pullback_mem hu hφ, supLE_pullback φ bu, by simpa⟩

open MumfordTateTateForms MumfordTateTateForms.LG LevelRing.Q in
theorem exists_sub_mem_unitForms (M : Model ι Ω) (M' : Model ι Ω') (hφ : IsHom Ω Ω' φ) :
    ∃ N : ℕ, N • riemannForm ℤ g - φᵀ * riemannForm ℤ g' * φ ∈ unitForms ι Ω := by
  obtain ⟨S, hS, symm, eq⟩ : ∃ S, IsHom Ω Ω S ∧ Sᵀ * riemannForm ℤ g = riemannForm ℤ g * S ∧
      φᵀ * riemannForm ℤ g' * φ = riemannForm ℤ g * S :=
    ⟨_, isHom_mul (isHom_rosati M.isPeriodMatrix M'.isPeriodMatrix hφ) hφ,
      by rw [← riemannForm_mul_rosati, rosati_mul, rosati_rosati], by rw [← Matrix.mul_assoc, riemannForm_mul_rosati]⟩
  let R : Subring (Mat (g + g) ℤ) :=
    { carrier := {α | IsHom Ω Ω α}, zero_mem' := isHom_zero, one_mem' := isHom_one Ω, add_mem' := isHom_add,
      mul_mem' := isHom_mul, neg_mem' h := by simpa using isHom_sub isHom_zero h }
  have same : StandardAlternatingMatrix₂ ℤ g = riemannForm ℤ g := rfl
  have adjoint : adj S = S := by
    have : StandardAlternatingMatrix₂ ℤ g * (StandardAlternatingMatrix₂ ℤ g * adj S) = StandardAlternatingMatrix₂ ℤ g * (StandardAlternatingMatrix₂ ℤ g * S) := by rw [uEadj, same, symm]
    simpa [← mul_assoc, same, Reduction.Rosati.riemannForm_mul_riemannForm] using this
  have hE := riemannForm_mem_unitForms M
  obtain ⟨N, hN⟩ := ProP.Comparison.Endomorphisms.exists_nsmul_sub_pullback_mem (R := R) hE
    (fun _ h _ => pullback_mem_unitForms h) hS (adjoint.symm ▸ hS)
  refine ⟨N + 1, ?_⟩
  convert add_mem (add_mem (pullback_mem_unitForms hE (isHom_sub (isHom_one Ω) hS))
    (pullback_mem_unitForms (riemannForm_mem_unitForms M') hφ)) hN using 1
  simp only [same, eq, transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, symm, succ_nsmul]
  abel

theorem exists_factor (M : Model ι Ω) (M' : Model ι Ω') (hφ : IsHom Ω Ω' φ) (k : ℕ) :
    ∃ N w, AnalyticAt ℂ w 0 ∧ SupLE ι 1 w ∧ w 0 = 1 ∧
      ∀ f ∈ ofDegree Ω' k, (fun x => f (φ.map Int.cast *ᵥ x)) * w ∈ ofDegree Ω N := by
  obtain ⟨N, hN⟩ := exists_sub_mem_unitForms M M' hφ
  obtain ⟨w, hw, bw, w0⟩ := nsmul_mem hN k
  refine ⟨k * N, w, hw.1 0, bw, w0, fun f hf => ?_⟩
  have := SetLike.mul_mem_graded (pullback_mem hf hφ) hw
  rwa [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, add_sub_cancel, smul_smul] at this

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Homs
