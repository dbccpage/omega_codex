import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.AnticyclotomicExtension

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb Ql cyc)
noncomputable section
namespace ArtinGalois.BNodes18

def AntiCycRank1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ℚ), a < 0 → (¬ ∃ b : ℚ, b ^ 2 = a) → ∀ lam mu : AbsGaloisRat → ℚ_[p],
  (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), lam (x * y) = lam x + lam y) → ContinuousOn lam (Gal (sqrtF a) : Set AbsGaloisRat) →
  (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal (sqrtF a), lam (c * h * c⁻¹) = -lam h) →
  (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), mu (x * y) = mu x + mu y) → ContinuousOn mu (Gal (sqrtF a) : Set AbsGaloisRat) →
  (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal (sqrtF a), mu (c * h * c⁻¹) = -mu h) →
  ∃ u v : ℚ_[p], (u ≠ 0 ∨ v ≠ 0) ∧ ∀ h ∈ Gal (sqrtF a), u * lam h = v * mu h

def ConjDistinctR0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (tt : Fin p → AbsGaloisRat),
  Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt → ∀ a b, a ≠ b → ∀ F' : Fld, FiniteDimensional ℚ F' →
  ∃ h ∈ Gal F' ⊓ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), d8.ψ ((tt a)⁻¹ * h * tt a) ≠ d8.ψ ((tt b)⁻¹ * h * tt b)

def ConjDistinctW : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (c : AbsGaloisRat) (Pv : Ideal Zb) (dW : ℕ)
  (aw : AbsGaloisRat → Fin dW → ℤ_[p]) (tt : Fin p → AbsGaloisRat), d9.IsAdaptedConjugation c → SmallV d8 Pv →
  IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW aw → Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt →
  ∀ a b, a ≠ b → ∀ F' : Fld, FiniteDimensional ℚ F' →
  ∃ h ∈ Gal F' ⊓ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), aw ((tt a)⁻¹ * h * tt a) ≠ aw ((tt b)⁻¹ * h * tt b)

def LargeImageOfConjugatesDistinct : Prop := ArtinGalois.BNodes16.AntiCyc → AntiCycRank1 → ConjDistinctR0 → ConjDistinctW → ArtinGalois.BNodes2.GlobalDataAuxiliaryProperty →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6)
  (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (L1 : Fld) (l3 : ℕ), ArtinGalois.BNodes16.L3 d1 L1 l3 →
  ArtinGalois.BNodes16.PropB2_4pp d9 d10 L1 l3

end ArtinGalois.BNodes18
