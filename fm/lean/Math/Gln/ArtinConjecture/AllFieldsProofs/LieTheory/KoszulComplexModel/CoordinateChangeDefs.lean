import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace ArtinAllFieldsProofs.P3_11
namespace KosC

def MinorMatrix₂ {ι ι' : Type} [LinearOrder ι] [LinearOrder ι'] (A : Matrix ι ι' ℂ) : Matrix (Finset ι) (Finset ι') ℂ :=
  Matrix.of fun S T => if h : T.card = S.card then (A.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin h)).det else 0

def koszulOperatorMatrix {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] (D : κ → Matrix δ δ ℂ) :
    Matrix (Finset κ × δ) (Finset κ × δ) ℂ :=
  Matrix.of fun Sr Tc => ∑ j ∈ Sr.1, if Tc.1 = Sr.1.erase j then
    ((-1 : ℂ) ^ (Sr.1.filter (· < j)).card) * D j Sr.2 Tc.2 else 0

end KosC

open KosC

def LamMul : Prop :=
  ∀ (ι ι' ι'' : Type) [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] [Fintype ι''] [LinearOrder ι'']
    (A : Matrix ι ι' ℂ) (B : Matrix ι' ι'' ℂ), MinorMatrix₂ (A * B) = MinorMatrix₂ A * MinorMatrix₂ B

def KoszulDifferentialChangeBasis : Prop :=
  ∀ (κ κ' δ : Type) [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ'] [Fintype δ] [DecidableEq δ]
    (Pn : Matrix κ' κ ℂ) (Pm : Matrix κ κ' ℂ), Pn * Pm = 1 → Pm * Pn = 1 → ∀ F : κ' → Matrix δ δ ℂ,
    Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pmᵀ) (1 : Matrix δ δ ℂ) * koszulOperatorMatrix (fun j => ∑ c, Pn c j • F c) =
      koszulOperatorMatrix F * Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pmᵀ) (1 : Matrix δ δ ℂ)

def KoszulCoordinateChange : Prop :=
  ∀ (κ κ' δ : Type) [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ'] [Fintype δ] [DecidableEq δ]
    (Pn : Matrix κ' κ ℂ) (Pm : Matrix κ κ' ℂ), Pn * Pm = 1 → Pm * Pn = 1 → ∀ F : κ' → Matrix δ δ ℂ,
    Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pmᵀ) (1 : Matrix δ δ ℂ) * Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pnᵀ) (1 : Matrix δ δ ℂ) = 1 ∧
    Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pnᵀ) (1 : Matrix δ δ ℂ) * Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pmᵀ) (1 : Matrix δ δ ℂ) = 1 ∧
    (∀ (S : Finset κ') (T : Finset κ), S.card ≠ T.card → MinorMatrix₂ Pmᵀ S T = 0) ∧
    Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pmᵀ) (1 : Matrix δ δ ℂ) * koszulOperatorMatrix (fun j => ∑ c, Pn c j • F c) =
      koszulOperatorMatrix F * Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pmᵀ) (1 : Matrix δ δ ℂ) ∧
    ∀ (D' : Matrix κ' κ' ℂ) (M : Matrix δ δ ℂ),
      Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pmᵀ) (1 : Matrix δ δ ℂ) * Matrix.kroneckerMap (· * ·) (UnitaryBaseChange.Lam (Pm * D' * Pn)ᵀ) M =
        Matrix.kroneckerMap (· * ·) (UnitaryBaseChange.Lam D'ᵀ) M * Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Pmᵀ) (1 : Matrix δ δ ℂ)

def KoszulChangeReduction : Prop := LamMul → KoszulDifferentialChangeBasis → KoszulCoordinateChange

end ArtinAllFieldsProofs.P3_11
