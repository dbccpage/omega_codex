import Gln.AnabelianGeometry.RiemannExistence.CharacteristicPolynomialStatements
import Gln.AnabelianGeometry.RiemannExistence.FiniteEtale.Statement

noncomputable section

namespace NonPolarizableAndCovers

def PrimitiveElementAway : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 → ∀ {Y : Type} [TopologicalSpace Y]
  (p : C(Y, Pts (Localization.Away h))), IsCoveringMap p → (∀ x, Finite (p ⁻¹' {x})) →
  ∀ b ∈ IntFun p, (∀ y y' : Y, p y = p y' → b y = b y' → y = y') → REp p

def PrimitiveElementReduction : Prop := A4P → BR → FiniteEtaleDef1 → PrimitiveElementAway
def CompositionOfConverse : Prop := RiemannExistenceConverse → FiniteEtaleDef2
def DivisionReduction : Prop := A4P → F2r
def ArtinReesReduction : Prop := A4P → ArtinReesCoprimeSeparation

end NonPolarizableAndCovers

end
