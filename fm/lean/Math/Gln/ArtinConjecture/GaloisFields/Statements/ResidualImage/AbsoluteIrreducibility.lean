import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.ConjugateDistinct

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb Ql cyc)
noncomputable section
namespace ArtinGalois.BNodes19

def ForAllAuxiliaryFieldData (X : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
    (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), AuxiliaryFieldDatum d9 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] d1 d2 d3 d4 d5 d6 d7 d8 d9 d10, X p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10

def AbsolutelyIrreducibleOnRestriction : Prop := ForAllAuxiliaryFieldData fun p _ _ d2 _ _ _ d6 d7 d8 d9 d10 =>
  ∀ c : AbsGaloisRat, d9.IsAdaptedConjugation c → ∀ Pv : Ideal Zb, SmallV d8 Pv → ∀ (dW : ℕ) (a : AbsGaloisRat → Fin dW → ℤ_[p]),
  IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW a → ∀ tt : Fin p → AbsGaloisRat, Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt →
  AbsIrr (d9.K ⊔ d10.Ω) (fun g => (d8.r0 g).val) ∧ AbsIrr (d9.K ⊔ d10.Ω) (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) a)
def IrreducibleOfConjugatesDistinct : Prop := ArtinGalois.BNodes18.ConjDistinctR0 → ArtinGalois.BNodes18.ConjDistinctW → AbsolutelyIrreducibleOnRestriction

def EigenvalueCondition : Prop := ForAllAuxiliaryFieldData fun p _ _ d2 _ _ _ d6 d7 d8 d9 d10 =>
  ∀ c : AbsGaloisRat, d9.IsAdaptedConjugation c → ∀ Pv : Ideal Zb, SmallV d8 Pv → ∀ (dW : ℕ) (a : AbsGaloisRat → Fin dW → ℤ_[p]),
  IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW a → ∀ tt : Fin p → AbsGaloisRat, Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt →
  ∀ s g₀ : AbsGaloisRat, g₀ ∈ Gal d9.F → (∀ x ∈ d9.K ⊔ d6.Mt, g₀ x = (c * s) x) → (∀ x ∈ d10.Ω, g₀ x = x) →
  ∀ lam : AbsGaloisRat → ℚ_[p], (∀ x ∈ Gal d9.K, ∀ y ∈ Gal d9.K, lam (x * y) = lam x + lam y) →
    ContinuousOn lam (Gal d9.K : Set AbsGaloisRat) → (∀ h ∈ Gal d9.K, lam (c * h * c⁻¹) = -lam h) →
    (∀ h ∈ Gal d9.K, lam (g₀ * h * g₀⁻¹) = lam h) → (∃ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), lam h ≠ 0) →
    ∃ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), lam ((h * g₀) ^ 2) ≠ 0 ∧
      (d8.r0 ((h * g₀) ^ 2)).val.charpoly.rootMultiplicity 1 = 1 ∧
      (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) a ((h * g₀) ^ 2)).charpoly.rootMultiplicity 1 = 1
def EigenvalueOfConjugatesDistinct : Prop := ArtinGalois.BNodes18.ConjDistinctR0 → ArtinGalois.BNodes18.ConjDistinctW → ArtinGalois.BNodes2.GlobalDataAuxiliaryProperty → EigenvalueCondition

def LargeImageOfIrreducibleEigenvalue : Prop := ArtinGalois.BNodes16.AntiCyc → ArtinGalois.BNodes18.AntiCycRank1 → AbsolutelyIrreducibleOnRestriction → EigenvalueCondition → ArtinGalois.BNodes2.GlobalDataAuxiliaryProperty →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6)
  (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (L1 : Fld) (l3 : ℕ), ArtinGalois.BNodes16.L3 d1 L1 l3 →
  ArtinGalois.BNodes16.PropB2_4pp d9 d10 L1 l3

end ArtinGalois.BNodes19
