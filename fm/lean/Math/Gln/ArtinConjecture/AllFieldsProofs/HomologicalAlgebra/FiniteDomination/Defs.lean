import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.AdelicLattices

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits Matrix ArtinSoluble.L.Op.FiniteDomination ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad

def ListEndo (Γ : Type) [Group Γ] (F : Ch Γ →ₗ[ℤ] Ch Γ) (L : ℕ) : Prop :=
  (∀ (γ : Γ) (z : Ch Γ), F (mp (γ * ·) z) = mp (γ * ·) (F z)) ∧
  F (dl []) = dl [] ∧
  (∀ z : Ch Γ, bd (F z) = F (bd z)) ∧
  (∀ s : List Γ, F (dl s) ∈ sp (fun _ => True) s.length) ∧
  (∀ s : List Γ, L < s.length → F (dl s) = 0)

def U3 (N : ℕ) : Subgroup (GL (Fin N) (Af ℚ)) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(3 : integralFiniteAdeles₈ ℚ)}))).ker.map
    (GeneralLinearGroup.map (integralFiniteAdeles₈ ℚ).subtype)

abbrev levelThreeCosetAction (N : ℕ) : MulAction (GL (Fin N) ℚ) (GL (Fin N) (Af ℚ) ⧸ U3 N) :=
  MulAction.compHom _ (GeneralLinearGroup.map (algebraMap ℚ (Af ℚ)))

def levelThreeBasePoint (N : ℕ) : GL (Fin N) (Af ℚ) ⧸ U3 N :=
  ((1 : GL (Fin N) (Af ℚ)) : GL (Fin N) (Af ℚ) ⧸ U3 N)

end ArtinAllFieldsProofs.Dim

end
