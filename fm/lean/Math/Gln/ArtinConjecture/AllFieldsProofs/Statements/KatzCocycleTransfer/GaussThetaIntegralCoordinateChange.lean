import Mathlib
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.Z.X

def HeadGaussPush : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (A : GL J ℂ) (H : J → Matrix J J ℂ) (α : ArtinSoluble.Z.K.Frac J),
    ArtinSoluble.Z.K.gauss (fun i => A.valᵀ * H i * A.val.map star) (ArtinSoluble.Z.K.push A⁻¹ α) = ArtinSoluble.Z.K.gauss H α

def HeadGaussReindex : Prop :=
  ∀ (J J' : Type) [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] (e : J ≃ J') (H : J → Matrix J J ℂ)
    (α : ArtinSoluble.Z.K.Frac J),
    ArtinSoluble.Z.K.gauss (fun i' => (H (e.symm i')).submatrix e.symm e.symm) (fun l u => α (l ∘ e) (u ∘ e)) = ArtinSoluble.Z.K.gauss H α

def HeadGaussPerm : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (π : Equiv.Perm J) (H : J → Matrix J J ℂ) (α : ArtinSoluble.Z.K.Frac J),
    ArtinSoluble.Z.K.gauss (fun i => H (π i)) α = ((Equiv.Perm.sign π : ℤ) : ℂ) * ArtinSoluble.Z.K.gauss H α

end ArtinAllFieldsProofs.Z.X
