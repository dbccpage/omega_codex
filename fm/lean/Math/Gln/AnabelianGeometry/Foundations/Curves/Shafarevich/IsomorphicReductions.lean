import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.ExtensionClosedConstants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.FormsHurwitz
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

namespace PadicSections.G.ShafarevichCurves
open _root_.PadicSections.B _root_.PadicSections.V PadicSections.G.UltralimitFunctionField IsLocalRing

def ForAlmostAllValuationRings {E : Type} [Field E] (P : ValuationSubring E → Prop) : Prop :=
  ∃ Z : Finset E, ∀ u : ValuationSubring E, u ≠ ⊤ → (∀ z ∈ Z, z ∈ u) → P u
def IsReductionOfMulTable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {T : Finset L} (D : DegreeOnePlaceMulTable E L T) {u : ValuationSubring E} [Field Fb]
    [Algebra (IsLocalRing.ResidueField u) Fb] (G : GoodRed E u L Fb) : Prop :=
  UnitsClosureSubring D.Z ≤ u.toSubring ∧ G.NoDefectBy D.x ∧ (∀ i, D.om i ∈ G.A) ∧ (∀ f ∈ T, G.A.valuation f = 1) ∧
  LinearIndependent (IsLocalRing.ResidueField u) (fun a : ℕ × Fin (D.m + 1) => G.red D.x ^ a.1 * G.red (D.om a.2)) ∧
  IntermediateField.adjoin (IsLocalRing.ResidueField u) (insert (G.red D.x) (Set.range fun i => G.red (D.om i))) = ⊤
def AlmostAllPlacesOffFinite : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : ValuationSubring (AlgebraicClosure K) → Prop), ForAlmostAllValuationRings P →
  ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u : ValuationSubring (AlgebraicClosure K), u ≠ ⊤ → HE.below u ∉ S → P u
def IsomorphicReductionsStatement : Prop := ∀ (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (AlgebraicClosure K) L]
    [Algebra F L] [Algebra L A], TowHyp K F L A → ∀ T : Finset L, (0 : L) ∉ T → Nonempty (DegreeOnePlaceMulTable (AlgebraicClosure K) L T)
def IsomorphicReductionsFiniteSet : Prop := ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [Algebra (AlgebraicClosure K) L] (T : Finset L) (D : DegreeOnePlaceMulTable (AlgebraicClosure K) L T),
  ForAlmostAllValuationRings fun u : ValuationSubring (AlgebraicClosure K) => ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb) (G : GoodRed (AlgebraicClosure K) u L Fb), IsReductionOfMulTable D G
def AuxiliaryStatementTwo : Prop := ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [Algebra (AlgebraicClosure K) L] (T : Finset L) (D : DegreeOnePlaceMulTable (AlgebraicClosure K) L T) (f : L)
    (V V' : HPlace (AlgebraicClosure K) L), ForAlmostAllValuationRings fun u : ValuationSubring (AlgebraicClosure K) => ∀ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb) (G : GoodRed (AlgebraicClosure K) u L Fb), IsReductionOfMulTable D G →
  (f ≠ 0 → G.A.valuation f = 1) ∧ (∀ W : HPlace (IsLocalRing.ResidueField u) Fb, G.RedAt V W → G.RedAt V' W → V = V') ∧
    (Transcendental (AlgebraicClosure K) f → G.NoDefectBy f)
def AlmostAllPlacesReductionClauses : Prop := ∀ (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (AlgebraicClosure K) L]
    [Algebra F L] [Algebra L A], TowHyp K F L A → ∀ (T : Finset L) (D : DegreeOnePlaceMulTable (AlgebraicClosure K) L T),
  ForAlmostAllValuationRings fun u : ValuationSubring (AlgebraicClosure K) => ∀ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb) (G : GoodRed (AlgebraicClosure K) u L Fb), IsReductionOfMulTable D G → (∃ x : F, G.NoDefectBy (algebraMap F L x)) ∧
    IntermediateField.adjoin (IsLocalRing.ResidueField u) (G.red '' (Set.range (algebraMap F L) ∩ (G.A : Set L))) = ⊤ ∧
    ∀ B : ValuationSubring L, (∀ c, algebraMap (AlgebraicClosure K) L c ∈ B ↔ c ∈ u) →
      (∀ f : F, algebraMap F L f ∈ B ↔ algebraMap F L f ∈ G.A) → B = G.A
def BoundedDegreeQuotientBoundedSupport : Prop := ∀ (m n : ℕ) (d : Fin (m + 1) → ℕ), ∃ N : ℕ, ∀ (k F' : Type) [Field k] [IsAlgClosed k] [Field F'] [Algebra k F']
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial k) (x : F') (om : Fin (m + 1) → F'), IsFunField k F' → MulTableDegreeCondition m d c →
  SatisfiesMulTable (algebraMap k F') c x om → LinearIndependent k (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) → functionDegree₂ k F' x = m + 1 →
  (∀ i, functionDegree₂ k F' (om i) ≤ d i) ∧ ∀ f : F', functionDegree₂ k F' f ≤ n → ∃ p q : Fin N × Fin (m + 1) → k, q ≠ 0 ∧
    f * ∑ a, q a • (x ^ a.1.1 * om a.2) = ∑ a, p a • (x ^ a.1.1 * om a.2)
def AuxiliaryProposition : Prop := ∀ (E ι J : Type) [Field E] [IsAlgClosed E] [Finite ι] [Finite J] (Λ : Subring E) (Φ : J → MvPolynomial ι Λ),
  (∃ z : ι → E, ∀ j, MvPolynomial.eval₂ Λ.subtype z (Φ j) = 0) ∨ ForAlmostAllValuationRings fun u : ValuationSubring E => ∀ (h : Λ ≤ u.toSubring)
    (z : ι → IsLocalRing.ResidueField u), ∃ j, MvPolynomial.eval₂ ((IsLocalRing.residue u).comp (Subring.inclusion h)) z (Φ j) ≠ 0
def HomOfIsomorphicReductions : Prop := ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [Algebra (AlgebraicClosure K) L] (L' : Type) [Field L'] [Algebra (AlgebraicClosure K) L'] (T : Finset L) (T' : Finset L')
    (D : DegreeOnePlaceMulTable (AlgebraicClosure K) L T) (D' : DegreeOnePlaceMulTable (AlgebraicClosure K) L' T'), Nonempty (L →ₐ[AlgebraicClosure K] L') ∨
  ForAlmostAllValuationRings fun u : ValuationSubring (AlgebraicClosure K) => ∀ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb) (G : GoodRed (AlgebraicClosure K) u L Fb)
    (Fb' : Type) (_ : Field Fb') (_ : Algebra (IsLocalRing.ResidueField u) Fb') (G' : GoodRed (AlgebraicClosure K) u L' Fb'), IsReductionOfMulTable D G → IsReductionOfMulTable D' G' → IsEmpty (Fb ≃ₐ[IsLocalRing.ResidueField u] Fb')
def HigherGenusIsomorphismStatement : Prop := ∀ (k L L' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] (g : ℕ),
  2 ≤ g → IsFunField k L → IsFunField k L' → IsGenus k L g → IsGenus k L' g → ∀ φ : L →ₐ[k] L', Function.Surjective φ
def ReductionClausesOfDeckMaps : Prop := AuxiliaryStatementTwo → AlmostAllPlacesReductionClauses
def HomOfReductionsImplication : Prop := BoundedDegreeQuotientBoundedSupport → AuxiliaryProposition → HomOfIsomorphicReductions



end PadicSections.G.ShafarevichCurves
