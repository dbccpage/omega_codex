import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TorsionWeilPairing

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

variable {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]

def Pic0ClassOfDegZero (D : HDiv k F) (hD : D.deg = 0) : PicardZero k F :=
  QuotientAddGroup.mk (⟨D, hD⟩ : DegreeZeroDivisors k F)

namespace FrobeniusModel

variable (m : FrobeniusModel q k F)

def piP : PicardZero k F →+ PicardZero k F := PicardZero.push placeDegreeAutInvariant_holds m.pi

def G : Set (PicardZero k F) := {x | m.piP x = x}

def T0 : Set (PicardZero k F) := {x | m.piP x = x ∧ ∃ n : ℕ, ((2 * q) ^ n) • x = 0}

def N0 : ℕ := Nat.card m.G / Nat.card m.T0

def A : Set (PicardZero k F) := {M | m.N0 • M = 0 ∧ m.piP M = m.Q • M}

def eP : PicardZero k F → PicardZero k F → k :=
  Classical.epsilon fun e => IsWeilPairingOfLevel m.N0 e ∧ WeilPairingProperties₂ m.N0 e

def chP (M c : PicardZero k F) : k :=
  m.eP (m.piP M) (m.piP (Classical.epsilon fun b => m.N0 • b = c) -
    Classical.epsilon fun b => m.N0 • b = c)

def W0 (g : ℤ) : Set (PicardZero k F) :=
  {x | m.piP x = x ∧ ∃ (D : HDiv k F) (hD : D.deg = 0), Pic0ClassOfDegZero D hD = x ∧
    LSp (D + (g - 1) • Finsupp.single m.P0 1) ≠ ⊥}

def cM (g : ℤ) (M : PicardZero k F) : k := ∑ᶠ x ∈ m.W0 g, m.chP M x

end FrobeniusModel

end

end O
end PadicSections
