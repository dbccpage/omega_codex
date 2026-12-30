import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Existence

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb Ql cyc)
noncomputable section
namespace ArtinGalois.BNodes16

def L3 (d1 : I1) (L1 : Fld) (l3 : ℕ) : Prop := l3.Prime ∧ UnrIn L1 l3 ∧ cubeRootTwoSplittingField ≤ L1 ∧ d1.Q' ≤ L1 ∧
  (∀ g ∈ Gal d1.Q', ∀ x ∈ L1, g x ∈ L1) ∧ d1.L = L1 ⊔ sqrtF (l3 : ℚ) ∧ ArtinGalois.Data.sq (l3 : ℚ) ∉ L1

section
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6}
  {d8 : I8 d7}
def PropB2_4pp (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (L1 : Fld) (l3 : ℕ) : Prop :=
  ∀ c : AbsGaloisRat, d9.IsAdaptedConjugation c → ∀ Pv : Ideal Zb, SmallV d8 Pv → ∀ (dW : ℕ) (a : AbsGaloisRat → Fin dW → ℤ_[p]),
  IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW a → ∀ tt : Fin p → AbsGaloisRat, Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt →
  (AbsIrr (d9.K ⊔ d10.Ω) (fun g => (d8.r0 g).val) ∧ AbsIrr (d9.K ⊔ d10.Ω) (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) a)) ∧
  ((∃ g, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g) ∧
    (∀ g, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g → General (p := p) d2.E g →
      ∃ O : Set AbsGaloisRat, IsOpen O ∧ g ∈ O ∧ ∀ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h → General (p := p) d2.E h) ∧
    ∀ O : Set AbsGaloisRat, IsOpen O → (∃ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h) →
      ∃ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h ∧ General (p := p) d2.E h) ∧
  ∀ s ∈ Gal d9.F, (∀ x ∈ L1 ⊔ d2.k ⊔ cyc p ⊔ d6.Mt, s x = x) → s (ArtinGalois.Data.sq (l3 : ℚ)) ≠ ArtinGalois.Data.sq (l3 : ℚ) →
    ∃ g ∈ Gal d9.F, (∀ x ∈ d9.K, g x = (c * s) x) ∧ (∀ x ∈ d10.Ω, g x = x) ∧ Good (p := p) d9.K c (g ^ 2) ∧
    (d8.r0 (g ^ 2)).val.charpoly.rootMultiplicity 1 = 1 ∧
    (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) a (g ^ 2)).charpoly.rootMultiplicity 1 = 1
end

def AntiCyc : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ℚ), a < 0 → (¬ ∃ b : ℚ, b ^ 2 = a) →
  ∃ lam : AbsGaloisRat → ℚ_[p], (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), lam (x * y) = lam x + lam y) ∧
    ContinuousOn lam (Gal (sqrtF a) : Set AbsGaloisRat) ∧ (∃ h ∈ Gal (sqrtF a), lam h ≠ 0) ∧
    ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal (sqrtF a), lam (c * h * c⁻¹) = -lam h
def LargeImageOfAnticyclotomic : Prop := AntiCyc → ArtinGalois.BNodes2.GlobalDataAuxiliaryProperty → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (L1 : Fld) (l3 : ℕ), L3 d1 L1 l3 →
  PropB2_4pp d9 d10 L1 l3

end ArtinGalois.BNodes16
