import Gln.AbelianVarieties.UniformBounds.BoundsPolynomialInDegree
import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices
import Gln.AbelianVarieties.UniformBounds.LatticeStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Module Matrix
open SiegelZilberPink.MumfordTateComplexityBound (Fld)

def Cyc {K : Ground} (χ : Gal K → ProfiniteIntegerRing) : Prop :=
  ∀ s (N : ℕ+) (ζ : Algebraic), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ ((χ s).1 N).val
abbrev DK {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} (Φ : Fr A g) (Φ' : Fr B g') : Prop :=
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)

def IsogenyClassCount : Prop := Var fun {K} _ A _ => ∀ e g (Φ : Fr A g) X Y, Real e Φ → (X + 1) ^ (4 * g ^ 2 + 1) ≤ Y →
  (∀ (B : AbelianVariety K) (Φ' : Fr B B.dimension), B.dimension = A.dimension → Real e Φ' → Iso Φ.L Φ'.L ⊤ X) → Classes Y A
def ComplementTransfer : Prop := Var fun A B => ∀ g g' (Φ : Fr A g) (Φ' : Fr B g') X, DK Φ Φ' →
  (DK Φ' Φ → DK Φ Φ → HasBoundedLeftInverses Φ.L Φ'.L X → Complement X A B) ∧ (Tate X A B → Congruent X A B)
def FewCMOfMumfordTate : Prop := CommutingComplexStructureUnique → PeriodBasesIntegralChange → MumfordTate → FewCommutativeHodgeGroupTori
def CyclotomicPolarisation : Prop := ∀ (K : Ground) [NumberField K], ∃ χ, Cyc χ ∧
  ∀ (A : AbelianVariety K) e g (Φ : Fr A g), Real e Φ → Pol χ Φ.L
def InvariantPairingEquivariance : Prop := Var fun {K} _ A _ => ∀ e g (Φ : Fr A g) χ E (u : _ →+ Additive (A.Point (e.comp (algebraMap K _)))),
  Real e Φ → Cyc χ → Inv χ Φ.L E → IsExponential u → ∃ P, IsBasis u.ker P Φ.L.j ∧ OverGround u P E
def OpenSubgroupFixedField₅ : Prop := Var fun {K} _ A _ => ∀ e g (Φ : Fr A g) Δ, Real e Φ → ContainsCongruenceKernel Φ.L Δ → ∃ k : Fld, FiniteDimensional ℚ k ∧
  finrank ℚ k ≤ finrank ℚ K * Δ.index ∧ ∀ s : Gal K, (∀ x, e x ∈ k → s x = x) → s ∈ Δ
def TorsionPointTable : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic) (G : GroupSchemeOver F) (t : TorsionCoordinateSystem α (Pts i G))
  U, Tors t → Dual t t U → IsEnd G ℤ → ∀ a ∈ U, ∃ k : ℤ, a = k • 1
def OpenImageTransfer : Prop := Var fun A _ => ∀ g (Φ : Fr A g) M X, g = 1 → 0 < M → M ≤ X → Lvl Φ.L M → Idx Φ.L X → OpenImage X A
def PowerBoundInequalities : Prop := ∀ R X m, SiegelEffective.Big R → (∀ n ≤ R, (X + 1) ^ (n ^ 2 + 1) ≤ pw 1 R X) ∧ X * X ^ 4 ≤ pw 1 R X ∧
  SiegelEffective.E 1 R * X * X ≤ pw 2 R X ∧ SiegelEffective.E 1 R * X ≤ pw 2 R X ∧
    pw 60 R ((SiegelEffective.E 1 R * X * (X * m)) ^ 2) ≤ (SiegelEffective.E 1 R * X * X * m + 2) ^ SiegelEffective.E 61 R

end AbelianUniformBounds
