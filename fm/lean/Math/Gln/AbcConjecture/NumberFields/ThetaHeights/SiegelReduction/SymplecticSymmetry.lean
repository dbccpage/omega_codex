module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Composition
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Translation
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Unimodular
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Inversion
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.SymplecticComposition
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.SymplecticBound
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Generators

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

structure TrackedSymmetry (g M : ℕ) extends ThetaSymmetry g M where
  matrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  matrix_mem : matrix ∈ symplecticGroup (Fin g) ℤ
  act_eq : ∀ τ, Siegel τ → act τ = mobius matrix τ

def TrackedSymmetry.refl (g M : ℕ) : TrackedSymmetry g M :=
  { ThetaSymmetry.refl g M with
    matrix := 1
    matrix_mem := one_mem _
    act_eq := fun τ _ => by
      show τ = _
      rw [mobius, mobiusDenom,
        show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      simp }

def TrackedSymmetry.comp {M : ℕ} (Γ₂ Γ₁ : TrackedSymmetry g M) : TrackedSymmetry g M :=
  { Γ₂.toThetaSymmetry.comp Γ₁.toThetaSymmetry with
    matrix := Γ₂.matrix * Γ₁.matrix
    matrix_mem := mul_mem Γ₂.matrix_mem Γ₁.matrix_mem
    act_eq := fun τ hτ => by
      show Γ₂.act (Γ₁.act τ) = _
      rw [Γ₁.act_eq τ hτ, Γ₂.act_eq _ (siegel_mobius Γ₁.matrix_mem hτ), mobius_mul Γ₁.matrix_mem _ hτ] }

theorem TrackedSymmetry.comp_act {M : ℕ} (Γ₂ Γ₁ : TrackedSymmetry g M) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Γ₂.comp Γ₁).act τ = Γ₂.act (Γ₁.act τ) := rfl

theorem TrackedSymmetry.siegel_act {M : ℕ} (Γ : TrackedSymmetry g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : Siegel (Γ.act τ) := by
  rw [Γ.act_eq τ hτ]
  exact siegel_mobius Γ.matrix_mem hτ

theorem Siegel.apply_zero_zero_ne_zero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos : 0 < (τ.map Complex.im) 0 0 := hτ.2.diag_pos
  simp [h] at hpos

theorem exists_trackedSymmetry_translation {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : TrackedSymmetry (g + 1) M, ∀ τ, Siegel τ → Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := exists_thetaSymmetry_translation (g := g) hM h4 k
  exact ⟨{ Θ with
    matrix := translationMatrix g k
    matrix_mem := translationMatrix_mem k
    act_eq := fun τ _ => by rw [hΘ, mobius_translationMatrix] }, fun τ _ => hΘ τ⟩

theorem exists_trackedSymmetry_unimodular {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) :
    ∃ Γ : TrackedSymmetry g M, ∀ τ, Siegel τ → Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := exists_thetaSymmetry_unimodular hM h4 hU
  exact ⟨{ Θ with
    matrix := unimodularMatrix U
    matrix_mem := unimodularMatrix_mem hU
    act_eq := fun τ _ => by rw [hΘ, mobius_unimodularMatrix hU] }, fun τ _ => hΘ τ⟩

theorem exists_trackedSymmetry_partialInversion {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : TrackedSymmetry (g + 1) M, ∀ τ, Siegel τ → Γ.act τ = partialInversion τ ∧
      ((Γ.act τ).map Complex.im).det * ‖τ 0 0‖ ^ 2 = (τ.map Complex.im).det := by
  obtain ⟨Θ, hΘ⟩ := exists_thetaSymmetry_partialInversion (g := g) hM h4
  refine ⟨{ Θ with
    matrix := inversionMatrix g
    matrix_mem := inversionMatrix_mem
    act_eq := fun τ hτ => by rw [hΘ, mobius_inversionMatrix hτ.apply_zero_zero_ne_zero] }, fun τ hτ => ?_⟩
  refine ⟨hΘ τ, ?_⟩
  have h := det_im_mobius inversionMatrix_mem hτ
  rw [det_mobiusDenom_inversionMatrix, mobius_inversionMatrix hτ.apply_zero_zero_ne_zero] at h
  rw [show Θ.act τ = partialInversion τ from hΘ τ]
  exact h

theorem TrackedSymmetry.bddAbove_det_im {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    BddAbove (Set.range fun Γ : TrackedSymmetry g M => ((Γ.act τ).map Complex.im).det) := by
  obtain ⟨κ, hκ, hle⟩ := exists_le_norm_det_mobiusDenom hτ
  refine ⟨(τ.map Complex.im).det / κ ^ 2, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  show ((Γ.act τ).map Complex.im).det ≤ _
  have hd := hle Γ.matrix Γ.matrix_mem
  have hpos : 0 < ‖(mobiusDenom Γ.matrix τ).det‖ ^ 2 := pow_pos (hκ.trans_le hd) 2
  have h := det_im_mobius Γ.matrix_mem hτ
  rw [← Γ.act_eq τ hτ] at h
  rw [eq_div_of_mul_eq hpos.ne' h]
  exact div_le_div_of_nonneg_left hτ.2.det_pos.le (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le hd 2)

end AbcNumberFields.ThetaHeights
