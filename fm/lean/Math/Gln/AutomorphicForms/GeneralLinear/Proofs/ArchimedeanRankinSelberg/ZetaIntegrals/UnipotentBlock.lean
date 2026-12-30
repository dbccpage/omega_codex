import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.BlockMatrixEntries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaUnipotentIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem upperLeftEmbedding_apply₂ (h : r ≤ n) (g : GL (Fin r) 𝕜) (a b : Fin n) : (up h g).val a b = if h' : a.val < r ∧ b.val < r then g.val ⟨a, h'.1⟩ ⟨b, h'.2⟩ else if a = b then 1 else 0 := by
  rw [GeneralLinearForms.Proofs₂.TriangularMatrixIdentities.up_val h g (fun a b => if h' : a < r ∧ b < r then g.val ⟨a, h'.1⟩ ⟨b, h'.2⟩ else 0) (fun a b => by rw [dif_pos ⟨a.2, b.2⟩])]
  unfold GeneralLinearForms.Proofs₂.TriangularMatrixIdentities.upF
  by_cases h' : a.val < r ∧ b.val < r
  · rw [if_pos h', dif_pos h']; exact dif_pos h'
  · rw [if_neg h', dif_neg h']; simp only [Fin.ext_iff]

def UnipotentBlockMatrix₃ (n : ℕ) {r : ℕ} (Y : Fin r → Fin (n - r - 1) → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := of fun a b =>
  if h : a.val < r ∧ r < b.val then Y ⟨a, h.1⟩ ⟨b.val - r - 1, by have := b.isLt; omega⟩ else 0

theorem hYv (hr : r ≤ n) (g : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : (hY g Y : GL (Fin n) 𝕜).val = (up hr g).val + UnipotentBlockMatrix₃ n Y := by
  have hu : IsUnit (of fun a b : Fin n => if ha : a.val < r then (if hb : b.val < r then g.val ⟨a, ha⟩ ⟨b, hb⟩ else if hc : r < b.val then Y ⟨a, ha⟩ ⟨b.val - r - 1, by omega⟩ else 0)
      else if a = b then (1 : 𝕜) else 0) :=
    GeneralLinearForms.Proofs₂.TriangularMatrixIdentities.isUnit_of_block_entries hr g _ (fun a b ha => by rw [dif_neg ha]) (fun a b ha hb => by rw [dif_pos ha, dif_pos hb])
  unfold hY
  rw [GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_val hu]
  ext a b
  rw [Matrix.add_apply, upperLeftEmbedding_apply₂, of_apply, UnipotentBlockMatrix₃, of_apply]
  by_cases ha : a.val < r
  · by_cases hb : b.val < r
    · have hc : ¬ r < b.val := by omega
      simp [ha, hb, hc]
    · have hne : a ≠ b := by intro h; rw [h] at ha; exact hb ha
      by_cases hc : r < b.val
      · simp [ha, hb, hc, hne]
      · simp [ha, hb, hc, hne]
  · simp [ha]

theorem unipotentBlock_mul_embedding (hr : r ≤ n) (g : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : UnipotentBlockMatrix₃ n Y * (up hr g).val = UnipotentBlockMatrix₃ n Y := by
  ext a b
  rw [Matrix.mul_apply]
  have : ∀ c, UnipotentBlockMatrix₃ n Y a c * (up hr g).val c b = UnipotentBlockMatrix₃ n Y a c * (if c = b then 1 else 0) := by
    intro c
    by_cases hc : a.val < r ∧ r < c.val
    · rw [upperLeftEmbedding_apply₂, dif_neg (by omega)]
    · simp only [UnipotentBlockMatrix₃, of_apply, dif_neg hc, zero_mul]
  simp only [this]
  simp

theorem hA (hr : r ≤ n) (g : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : (hY g Y : GL (Fin n) 𝕜) = hY 1 Y * up hr g := by
  apply Units.ext
  rw [Units.val_mul, hYv hr, hYv hr, map_one, Units.val_one, Matrix.add_mul, Matrix.one_mul, unipotentBlock_mul_embedding]

end GeneralLinearForms.Proofs₂.ZetaUnipotentIntegral
