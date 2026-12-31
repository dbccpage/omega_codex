module

public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Symplectic
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Gln.AbelianVarieties.ThetaHeight.SymplecticGenerators

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

variable {g : ℕ}

def translationMatrix (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (ThetaHeightTheory.Fresh.translation_holds g k).choose

theorem translationMatrix_mem (k : ℤ) : translationMatrix g k ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (ThetaHeightTheory.Fresh.translation_holds g k).choose_spec.1

theorem mobius_translationMatrix (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    mobius (translationMatrix g k) τ = τ + Matrix.single 0 0 (k : ℂ) :=
  (ThetaHeightTheory.Fresh.translation_holds g k).choose_spec.2 τ

open Classical in
def unimodularMatrix (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  if h : IsUnit U.det then (ThetaHeightTheory.Fresh.unimodular_holds g U h).choose else 1

theorem unimodularMatrix_mem {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    unimodularMatrix U ∈ symplecticGroup (Fin g) ℤ := by
  rw [unimodularMatrix, dif_pos hU]
  exact (ThetaHeightTheory.Fresh.unimodular_holds g U hU).choose_spec.1

theorem mobius_unimodularMatrix {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    mobius (unimodularMatrix U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  rw [unimodularMatrix, dif_pos hU]
  exact (ThetaHeightTheory.Fresh.unimodular_holds g U hU).choose_spec.2 τ

def inversionMatrix (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (ThetaHeightTheory.Fresh.inversion_holds g).choose

theorem inversionMatrix_mem : inversionMatrix g ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (ThetaHeightTheory.Fresh.inversion_holds g).choose_spec.1

theorem det_mobiusDenom_inversionMatrix (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (mobiusDenom (inversionMatrix g) τ).det = τ 0 0 :=
  ((ThetaHeightTheory.Fresh.inversion_holds g).choose_spec.2 τ).1

theorem mobius_inversionMatrix {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    mobius (inversionMatrix g) τ = partialInversion τ :=
  ((ThetaHeightTheory.Fresh.inversion_holds g).choose_spec.2 τ).2 h

end AbcNumberFields.ThetaHeights
