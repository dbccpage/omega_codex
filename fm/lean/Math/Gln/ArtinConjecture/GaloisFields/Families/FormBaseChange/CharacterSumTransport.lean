import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.IsomorphicCompletions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8f_ord
open ArtinGaloisProofs.F13_zero (cval)
variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem n1_zero (U : WD x 1) : U.N = 0 := by
  have h := (U.nil.map (Matrix.uniqueRingEquiv (m := Fin 1) (A := ℂ)).toRingHom).eq_zero
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  exact h

theorem sum_N {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) : V.N = 0 := by
  obtain ⟨J, hu, hN, -⟩ := ArtinGaloisProofs.F13_zero.sum_mat h
  simp only [n1_zero, Matrix.zero_apply, Matrix.diagonal_zero, Matrix.mul_zero] at hN
  exact hu.mul_left_eq_zero.1 hN

theorem sum_iso {U : Fin n → WD x 1} {V V' : WD x n} (h : WD.IsSum U 0 V) (hi : V'.Iso V) : WD.IsSum U 0 V' := by
  obtain ⟨J, hu, -, hρ⟩ := ArtinGaloisProofs.F13_zero.sum_mat h
  obtain ⟨X, hXN, hXρ⟩ := hi
  have hN : V'.N = 0 := by
    rw [sum_N h, zero_mul] at hXN
    exact X.isUnit.mul_right_eq_zero.1 hXN.symm
  refine ArtinGaloisProofs.F13_zero.sum_of_mat ((X⁻¹ : GL (Fin n) ℂ).val * J) ((X⁻¹).isUnit.mul hu) ?_ fun g => ?_
  · simp [hN, n1_zero]
  · have e1 : V'.ρ g = (X⁻¹ : GL (Fin n) ℂ).val * V.ρ g * X.val := by
      rw [Matrix.mul_assoc, hXρ g, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv_cancel_left, hρ g, Matrix.mul_assoc]

theorem characterValue_eq_of_isRes {e : Ext x y} {U : WD x 1} {U' : WD y 1} (h : WD.IsRes e U U') {g' : y.W} {g : x.W}
    (hi : e.Im g' g) : cval U' g' = cval U g := by
  obtain ⟨X, -, hX⟩ := h
  have h1 := congrFun (congrFun (hX g' g hi) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one] at h1
  have hX0 : X.val 0 0 ≠ 0 := by
    have := ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
    rwa [Matrix.det_unique] at this
  show U'.ρ g' 0 0 = U.ρ g 0 0
  exact mul_right_cancel₀ hX0 (h1.trans (mul_comm _ _))

theorem sum_res {e : Ext x y} (hex : ∀ g' : y.W, ∃ g, e.Im g' g) {U : Fin n → WD x 1} {V : WD x n}
    {R : WD y n} (h : WD.IsSum U 0 V) (hr : WD.IsRes e V R) :
    ∃ U' : Fin n → WD y 1, WD.IsSum U' 0 R ∧ ∀ j g' g, e.Im g' g → cval (U' j) g' = cval (U j) g := by
  choose U' hU' using fun j => ArtinGaloisProofs.LocalParameterResInd.res_ex e (U j)
  exact ⟨U', ArtinGaloisProofs.DegreeOneInductionRestriction.isSum_res e hex (fun _ => rfl) h hU' hr, fun j g' g hi => characterValue_eq_of_isRes (hU' j) hi⟩

theorem dual_symm' {V U : WD x n} (h : V.IsDual U) : U.IsDual V := by
  obtain ⟨M, h1, h2⟩ := h
  have hM : IsUnit (M.val)ᵀ := (Matrix.isUnit_transpose _).2 M.isUnit
  refine ⟨hM.unit, ?_, fun w => ?_⟩
  · rw [IsUnit.unit_spec]
    have := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul] at this
    rw [this, neg_neg]
  · rw [IsUnit.unit_spec]
    have := congrArg Matrix.transpose (h2 w)
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc] at this

theorem transport {e : Ext x y} (hex : ∀ g' : y.W, ∃ g, e.Im g' g) (b : Prop) {V V1 : WD x n}
    {V0 V1' R : WD y n} (hR : WD.IsRes e V R) (hiso : V0.Iso R) (hV1 : (b → V1 = V) ∧ (¬ b → V.IsDual V1))
    (hV1' : (b → V1' = V0) ∧ (¬ b → V0.IsDual V1')) {U : Fin n → WD x 1} (hU : WD.IsSum U 0 V1) :
    ∃ U' : Fin n → WD y 1, WD.IsSum U' 0 V1' ∧ ∀ j g' g, e.Im g' g → cval (U' j) g' = cval (U j) g := by
  by_cases hb : b
  · rw [hV1.1 hb] at hU
    rw [hV1'.1 hb]
    obtain ⟨U', h1, h2⟩ := sum_res hex hU hR
    exact ⟨U', sum_iso h1 hiso, h2⟩
  · have hs := ArtinGaloisProofs.F13_zero.sum_dual (sum_N hU) hU (dual_symm' (hV1.2 hb))
    obtain ⟨U'', h1, h2⟩ := sum_res hex hs hR
    have h3 := sum_iso h1 hiso
    refine ⟨fun i => ArtinGaloisProofs.F13_zero.inverseCharacter₅ (U'' i), ArtinGaloisProofs.F13_zero.sum_dual (sum_N h3) h3 (hV1'.2 hb), fun j g' g hi => ?_⟩
    rw [ArtinGaloisProofs.F13_zero.cval_inverseCharacter, h2 j g' g hi, ArtinGaloisProofs.F13_zero.cval_inverseCharacter, inv_inv]

theorem rho_eq_one_of_characterValue_eq_one {U : WD x 1} {g : x.W} (h : cval U g = 1) : U.ρ g = 1 := by
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  have h' : U.ρ g 0 0 = 1 := h
  simpa using h'

end ArtinGaloisProofs.F8f_ord
