import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple

set_option autoImplicit false

open scoped Matrix
open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat Gal)
noncomputable section
namespace ArtinGalois.BNodes9

def HassePrincipleH2Odd : Prop := ∀ (F : Fld), FiniteDimensional ℚ F → ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (d : ℕ)
  (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)),
  (∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) → (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ h ∈ Gal F1 ⊓ Gal F, ρ h = 1) →
  Nat.Coprime (Nat.card (ρ '' (Gal F : Set AbsGaloisRat))) l →
  ∀ z, IsContinuousTwoCocycle ρ F z → (∀ v : PlaceOfAlgebraicClosure, (∀ P, v = .inl P → P.IsMaximal) → IsContinuousTwoCoboundary ρ (DecompositionGroupAt₂ F v) z) →
    IsContinuousTwoCoboundary ρ (Gal F) z
def Hasse2 : Prop := ∀ F : Fld, FiniteDimensional ℚ F → ∀ z : AbsGaloisRat → AbsGaloisRat → Fin 1 → ZMod 2,
  IsContinuousTwoCocycle (d := 1) (fun _ => 1) F z → (∀ v : PlaceOfAlgebraicClosure, (∀ P, v = .inl P → P.IsMaximal) → IsContinuousTwoCoboundary (fun _ => 1) (DecompositionGroupAt₂ F v) z) →
  IsContinuousTwoCoboundary (fun _ => 1) (Gal F) z
def HassePrincipleH2OfBrauerTwo : Prop := Hasse2 → ArtinGalois.BNodes7.HassePrincipleH2


def LocHom {l : ℕ} (H : Subgroup AbsGaloisRat) (f : AbsGaloisRat → ZMod l) : Prop :=
  (∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a + f b) ∧ ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ H, ∀ h ∈ H ⊓ Gal F1, f (a * h) = f a
def KummerCore : Prop := ∀ (F : Fld), FiniteDimensional ℚ F → ∀ (l : ℕ), l.Prime → (∀ z : DworkFamily.St.Qb, z ^ l = 1 → z ∈ F) →
  ∀ (Z : Finset PlaceOfAlgebraicClosure) (χ : PlaceOfAlgebraicClosure → AbsGaloisRat → ZMod l), (∀ v ∈ Z, ∀ P, v = .inl P → P.IsMaximal) →
  (∀ v ∈ Z, ∀ v' ∈ Z, IsSamePlace F v v' → v = v') → (∀ v ∈ Z, LocHom (DecompositionGroupAt₂ F v) (χ v)) →
  ∃ ψ : AbsGaloisRat → ZMod l, LocHom (Gal F) ψ ∧ ∀ v ∈ Z, ∀ g ∈ DecompositionGroupAt₂ F v, ψ g = χ v g
def H1SurjectiveOfKummer : Prop := KummerCore → ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses

end ArtinGalois.BNodes9
