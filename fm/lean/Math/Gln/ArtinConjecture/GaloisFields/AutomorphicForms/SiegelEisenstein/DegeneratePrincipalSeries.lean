import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TEis
open Matrix ArtinGalois.UnitaryWeilRepresentation

variable {A : Type} [CommRing A] (c : A ≃+* A) {N : ℕ}

def IsHerm (b : Matrix (Fin N) (Fin N) A) : Prop := dag c b = b

def nMat (b : Matrix (Fin N) (Fin N) A) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) A := fromBlocks 1 b 0 1

def mMat (a : GL (Fin N) A) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) A := fromBlocks a.1 0 0 (dag c (a⁻¹).1)

def InP (g : GL (Fin N ⊕ Fin N) A) : Prop := g ∈ DoubledUnitaryGroup c N ∧ g.1.toBlocks₂₁ = 0

def InBig (g : GL (Fin N ⊕ Fin N) A) : Prop := g ∈ DoubledUnitaryGroup c N ∧ IsUnit g.1.toBlocks₂₁.det

def UnipotentMemUnitaryIffHermitian : Prop :=
  ∀ (A : Type) [CommRing A] (c : A ≃+* A) (N : ℕ), IsInvol c → ∀ b : Matrix (Fin N) (Fin N) A,
    (∃ g : GL (Fin N ⊕ Fin N) A, g.1 = nMat b ∧ g ∈ DoubledUnitaryGroup c N) ↔ IsHerm c b

def SiegelLeviAndJMemUnitary : Prop :=
  ∀ (A : Type) [CommRing A] (c : A ≃+* A) (N : ℕ), IsInvol c →
    (∀ a : GL (Fin N) A, ∃ g : GL (Fin N ⊕ Fin N) A, g.1 = mMat c a ∧ g ∈ DoubledUnitaryGroup c N) ∧
    ∃ w : GL (Fin N ⊕ Fin N) A, w.1 = J N ∧ w ∈ DoubledUnitaryGroup c N

def LeviDec : Prop :=
  ∀ (A : Type) [CommRing A] (c : A ≃+* A) (N : ℕ), IsInvol c → ∀ g : GL (Fin N ⊕ Fin N) A, InP c g →
    ∃! ba : Matrix (Fin N) (Fin N) A × GL (Fin N) A, IsHerm c ba.1 ∧ g.1 = nMat ba.1 * mMat c ba.2

def BigCell : Prop :=
  ∀ (A : Type) [CommRing A] (c : A ≃+* A) (N : ℕ), IsInvol c → ∀ g : GL (Fin N ⊕ Fin N) A, InBig c g →
    ∃! b : Matrix (Fin N) (Fin N) A, IsHerm c b ∧ ∃ p : GL (Fin N ⊕ Fin N) A, InP c p ∧ g.1 = p.1 * J N * nMat b

def levi (p : GL (Fin N ⊕ Fin N) A) : Matrix (Fin N) (Fin N) A := p.1.toBlocks₁₁

def IsSection [MeasurableSpace A] (μ : MeasureTheory.Measure A) (absA : A → ℝ) (χ : Aˣ →* ℂˣ) (s : ℂ)
    (f : DoubledUnitaryGroup c N → ℂ) : Prop :=
  IsModulus μ absA ∧ ∀ p g : DoubledUnitaryGroup c N, p.1.1.toBlocks₂₁ = 0 → ∃ u : Aˣ, u.1 = (levi p.1).det ∧
    f (p * g) = (χ u : ℂ) * ((absA u.1 : ℝ) : ℂ) ^ (s + (N : ℂ) / 2) * f g

end ArtinGalois.TEis
