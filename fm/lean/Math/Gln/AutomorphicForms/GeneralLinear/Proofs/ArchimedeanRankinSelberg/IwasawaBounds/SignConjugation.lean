import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.CyclicConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.BlockMatrixEntries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclicShiftConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cyclicShift_pow_eq_permMatrix (r : ℕ) : (sg n ^ r : GL (Fin n) 𝕜) = pm ((finRotate n) ^ r) := by
  apply Units.ext
  have := GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability.rotation_pow_mul_val_eq_submatrix (𝕜 := 𝕜) (n := n) r 1
  rw [mul_one] at this
  rw [this]; rfl

theorem conj_cyclePow_val_apply (r : ℕ) (A : GL (Fin n) 𝕜) (a b : Fin n) : (sg n ^ r * A * (sg n ^ r)⁻¹).val a b = A.val (((finRotate n) ^ r) a) (((finRotate n) ^ r) b) := by
  rw [mul_assoc, GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability.rotation_pow_mul_val_eq_submatrix, Matrix.submatrix_apply, Units.val_mul, Matrix.mul_apply, cyclicShift_pow_eq_permMatrix]
  have hi : ∀ c, ((pm ((finRotate n) ^ r) : GL (Fin n) 𝕜)⁻¹).val c b = if c = ((finRotate n) ^ r) b then 1 else 0 := by
    intro c
    show ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (Equiv.refl _) ((finRotate n) ^ r)) c b = _
    simp [Matrix.one_apply]
  simp only [hi, id]
  simp

theorem main : BlockMatrixCyclicConjugation := by
  intro 𝕜 _ n r hr h Y a b
  rw [conj_cyclePow_val_apply]
  set π := (finRotate n) ^ r with hπ
  have va := GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability.rv hr a
  have vb := GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability.rv hr b
  rw [← hπ] at va vb
  have hu : IsUnit (of fun a b : Fin n => if ha : a.val < r then (if hb : b.val < r then h.val ⟨a, ha⟩ ⟨b, hb⟩ else if hc : r < b.val then Y ⟨a, ha⟩ ⟨b.val - r - 1, by omega⟩ else 0)
      else if a = b then (1 : 𝕜) else 0) :=
    GeneralLinearForms.Proofs₂.TriangularMatrixIdentities.isUnit_of_block_entries hr.le h _ (fun a b ha => by rw [dif_neg ha]) (fun a b ha hb => by rw [dif_pos ha, dif_pos hb])
  unfold hY
  rw [GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_val hu, of_apply]
  have ha' := a.isLt
  have hb' := b.isLt
  by_cases h1 : n - r ≤ a.val
  · have e1 : (π a).val = a.val - (n - r) := by rw [va, if_neg (by omega)]; omega
    rw [dif_pos h1, dif_pos (by omega)]
    by_cases h2 : n - r ≤ b.val
    · have e2 : (π b).val = b.val - (n - r) := by rw [vb, if_neg (by omega)]; omega
      rw [dif_pos h2, dif_pos (by omega)]
      have f1 : (⟨(π a).val, by omega⟩ : Fin r) = ⟨a.val - (n - r), by omega⟩ := Fin.ext e1
      have f2 : (⟨(π b).val, by omega⟩ : Fin r) = ⟨b.val - (n - r), by omega⟩ := Fin.ext e2
      rw [f1, f2]
    · have e2 : (π b).val = b.val + r := by rw [vb, if_pos (by omega)]
      rw [dif_neg h2, dif_neg (by omega)]
      by_cases h3 : 0 < b.val
      · rw [dif_pos h3, dif_pos (by omega)]
        congr 1
        · exact Fin.ext e1
        · exact Fin.ext (by show (π b).val - r - 1 = b.val - 1; omega)
      · rw [dif_neg h3, dif_neg (by omega)]
  · have e1 : (π a).val = a.val + r := by rw [va, if_pos (by omega)]
    rw [dif_neg h1, dif_neg (by omega)]
    simp only [π.injective.eq_iff]

end GeneralLinearForms.Proofs₂.CyclicShiftConjugation
