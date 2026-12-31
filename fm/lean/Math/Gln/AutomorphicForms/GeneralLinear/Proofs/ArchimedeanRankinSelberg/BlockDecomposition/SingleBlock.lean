import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.BlockMatrixEntries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem upperLeftEmbedding_val_apply₂ (h : r ≤ n) (g : GL (Fin r) 𝕜) (a b : Fin n) : (up h g).val a b = if h' : a.val < r ∧ b.val < r then g.val ⟨a, h'.1⟩ ⟨b, h'.2⟩ else if a = b then 1 else 0 := by
  rw [GeneralLinearForms.Proofs₂.TriangularMatrixIdentities.up_val h g (fun a b => if h' : a < r ∧ b < r then g.val ⟨a, h'.1⟩ ⟨b, h'.2⟩ else 0) (fun a b => by rw [dif_pos ⟨a.2, b.2⟩])]
  unfold GeneralLinearForms.Proofs₂.TriangularMatrixIdentities.upF
  by_cases h' : a.val < r ∧ b.val < r
  · rw [if_pos h', dif_pos h']; exact dif_pos h'
  · rw [if_neg h', dif_neg h']; simp only [Fin.ext_iff]

def OffDiagonalBlockMatrix₂ (n : ℕ) {r : ℕ} (Y : Fin r → Fin (n - r - 1) → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := of fun a b =>
  if h : a.val < r ∧ r < b.val then Y ⟨a, h.1⟩ ⟨b.val - r - 1, by have := b.isLt; omega⟩ else 0

theorem hYv (hr : r ≤ n) (g : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : (hY g Y : GL (Fin n) 𝕜).val = (up hr g).val + OffDiagonalBlockMatrix₂ n Y := by
  have hu : IsUnit (of fun a b : Fin n => if ha : a.val < r then (if hb : b.val < r then g.val ⟨a, ha⟩ ⟨b, hb⟩ else if hc : r < b.val then Y ⟨a, ha⟩ ⟨b.val - r - 1, by omega⟩ else 0)
      else if a = b then (1 : 𝕜) else 0) :=
    GeneralLinearForms.Proofs₂.TriangularMatrixIdentities.isUnit_of_block_entries hr g _ (fun a b ha => by rw [dif_neg ha]) (fun a b ha hb => by rw [dif_pos ha, dif_pos hb])
  unfold hY
  rw [GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_val hu]
  ext a b
  rw [Matrix.add_apply, upperLeftEmbedding_val_apply₂, of_apply, OffDiagonalBlockMatrix₂, of_apply]
  by_cases ha : a.val < r
  · by_cases hb : b.val < r
    · have hc : ¬ r < b.val := by omega
      simp [ha, hb, hc]
    · have hne : a ≠ b := by intro h; rw [h] at ha; exact hb ha
      by_cases hc : r < b.val
      · simp [ha, hb, hc, hne]
      · simp [ha, hb, hc, hne]
  · simp [ha]

theorem nilpotentBlock_mul_embedding (hr : r ≤ n) (g : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : OffDiagonalBlockMatrix₂ n Y * (up hr g).val = OffDiagonalBlockMatrix₂ n Y := by
  ext a b
  rw [Matrix.mul_apply]
  have : ∀ c, OffDiagonalBlockMatrix₂ n Y a c * (up hr g).val c b = OffDiagonalBlockMatrix₂ n Y a c * (if c = b then 1 else 0) := by
    intro c
    by_cases hc : a.val < r ∧ r < c.val
    · rw [upperLeftEmbedding_val_apply₂, dif_neg (by omega)]
    · simp only [OffDiagonalBlockMatrix₂, of_apply, dif_neg hc, zero_mul]
  simp only [this]
  simp

theorem sum_eq_sum_castLE_of_eq_zero (hr : r ≤ n) (F : Fin n → 𝕜) (hF : ∀ c : Fin n, ¬ c.val < r → F c = 0) : ∑ c, F c = ∑ k : Fin r, F (Fin.castLE hr k) := by
  have e : ∑ k : Fin r, F (Fin.castLE hr k) = ∑ c ∈ Finset.univ.map (Fin.castLEEmb hr), F c := by rw [Finset.sum_map]; rfl
  rw [e]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hF c fun hlt => hc ?_
  exact Finset.mem_map.mpr ⟨⟨c.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

theorem embedding_mul_nilpotentBlock (hr : r ≤ n) (y : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : (up hr y).val * OffDiagonalBlockMatrix₂ n Y = OffDiagonalBlockMatrix₂ n (of.symm (y.val * of Y)) := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases hb : r < b.val
  · by_cases ha : a.val < r
    · rw [sum_eq_sum_castLE_of_eq_zero hr _ (fun c hc => by simp only [OffDiagonalBlockMatrix₂, of_apply, dif_neg (show ¬ (c.val < r ∧ r < b.val) by tauto), mul_zero])]
      simp only [OffDiagonalBlockMatrix₂, of_apply]
      rw [dif_pos ⟨ha, hb⟩]
      show _ = (y.val * of Y) ⟨a, ha⟩ _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [upperLeftEmbedding_val_apply₂, dif_pos ⟨ha, k.2⟩, dif_pos ⟨k.2, hb⟩]
      rfl
    · have : ∀ c, (up hr y).val a c * OffDiagonalBlockMatrix₂ n Y c b = 0 := by
        intro c
        by_cases hc : c.val < r
        · rw [upperLeftEmbedding_val_apply₂, dif_neg (by tauto), if_neg (by intro h; rw [h] at ha; exact ha hc), zero_mul]
        · simp only [OffDiagonalBlockMatrix₂, of_apply, dif_neg (show ¬ (c.val < r ∧ r < b.val) by tauto), mul_zero]
      simp only [this, Finset.sum_const_zero]
      simp only [OffDiagonalBlockMatrix₂, of_apply, dif_neg (show ¬ (a.val < r ∧ r < b.val) by tauto)]
  · have : ∀ c, (up hr y).val a c * OffDiagonalBlockMatrix₂ n Y c b = 0 := fun c => by
      simp only [OffDiagonalBlockMatrix₂, of_apply, dif_neg (show ¬ (c.val < r ∧ r < b.val) by tauto), mul_zero]
    simp only [this, Finset.sum_const_zero]
    simp only [OffDiagonalBlockMatrix₂, of_apply, dif_neg (show ¬ (a.val < r ∧ r < b.val) by tauto)]

theorem hA (hr : r ≤ n) (g : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : (hY g Y : GL (Fin n) 𝕜) = hY 1 Y * up hr g := by
  apply Units.ext
  rw [Units.val_mul, hYv hr, hYv hr, map_one, Units.val_one, Matrix.add_mul, Matrix.one_mul, nilpotentBlock_mul_embedding]

theorem hB (hr : r ≤ n) (y g : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) : (hY (y * g) (of.symm (y.val * of Y)) : GL (Fin n) 𝕜) = up hr y * hY g Y := by
  apply Units.ext
  rw [Units.val_mul, hYv hr, hYv hr, map_mul, Units.val_mul, Matrix.mul_add, embedding_mul_nilpotentBlock]

theorem extendBlock_zero_eq_up (hr : r ≤ n) (y : GL (Fin r) 𝕜) : (hY y 0 : GL (Fin n) 𝕜) = up hr y := by
  apply Units.ext
  rw [hYv hr]
  have : OffDiagonalBlockMatrix₂ n (0 : Fin r → Fin (n - r - 1) → 𝕜) = 0 := by
    ext a b; simp [OffDiagonalBlockMatrix₂]
  rw [this, add_zero]

end GeneralLinearForms.Proofs₂.BlockEquivariance
