import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks

set_option autoImplicit false

open scoped Matrix
open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat Gal)
noncomputable section
namespace ArtinGalois.BNodes7

def H1SurjectsOntoLocalClasses : Prop := ∀ (F : Fld), FiniteDimensional ℚ F → ∀ (l : ℕ), l.Prime → ∀ (d : ℕ)
  (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)),
  (∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) → (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ h ∈ Gal F1 ⊓ Gal F, ρ h = 1) →
  Nat.Coprime (Nat.card (ρ '' (Gal F : Set AbsGaloisRat))) l →
  (∀ (Z : Finset PlaceOfAlgebraicClosure) (cv : PlaceOfAlgebraicClosure → AbsGaloisRat → Fin d → ZMod l), (∀ v ∈ Z, (∀ P, v = .inl P → P.IsMaximal)) → (∀ v ∈ Z, ∀ v' ∈ Z, IsSamePlace F v v' → v = v') →
    (∀ v ∈ Z, IsContinuousOneCocycle ρ (DecompositionGroupAt₂ F v) (cv v)) →
    ∃ c, IsContinuousOneCocycle ρ (Gal F) c ∧ ∀ v ∈ Z, Coh ρ (DecompositionGroupAt₂ F v) c (cv v))
def HassePrincipleH2 : Prop := ∀ (F : Fld), FiniteDimensional ℚ F → ∀ (l : ℕ), l.Prime → ∀ (d : ℕ)
  (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)),
  (∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) → (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ h ∈ Gal F1 ⊓ Gal F, ρ h = 1) →
  Nat.Coprime (Nat.card (ρ '' (Gal F : Set AbsGaloisRat))) l →
  ∀ z, IsContinuousTwoCocycle ρ F z → (∀ v : PlaceOfAlgebraicClosure, (∀ P, v = .inl P → P.IsMaximal) → IsContinuousTwoCoboundary ρ (DecompositionGroupAt₂ F v) z) →
    IsContinuousTwoCoboundary ρ (Gal F) z
def LocalGlobalCohomologyOfParts : Prop := H1SurjectsOntoLocalClasses → HassePrincipleH2 → LemmaB1_1

end ArtinGalois.BNodes7
