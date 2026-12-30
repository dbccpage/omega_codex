import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentReductions

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open MultiplicityOne₂ B FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField
def HighGenusFunctionPairs : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L →
    ∀ g : ℕ, IsGenus k L g → 2 ≤ g → ∀ N : ℕ,
      {PP : HPlace k L × HPlace k L | ∃ f, HasOnlyZeroAndOnlyPole PP.1 PP.2 f ∧ functionDegree₂ k L f ≤ N}.Finite
def DescentOfDiagonalNoCusps : Prop :=
  ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite → ∀ (o o' : MarkedFamilyMember F)
    (Th : LimIso F U (fun _ => o) (fun _ => o')), 2 ≤ F.g → (∀ i (P P₀ : HPlace F.k (F.L i)), P ≠ P₀ → ∃ f, HasOnlyZeroAndOnlyPole P P₀ f) →
    ∃ th : F.L o.i ≃+* F.L o'.i, ∀ f (x : Th.D.Sf) (x' : Th.D'.Sf), Th.D.iota x = mk U (fun _ => f) →
      Th.th (algebraMap _ _ x) = algebraMap _ _ x' → Th.D'.iota x' = mk U fun _ => th f
def PowerFixesPlace : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) Q (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), twFrob Q ph →
    ∀ a : C.L ≃ₐ[C.k] C.L, ∃ (r : ℕ) (P : HPlace C.k C.L), 1 ≤ r ∧ ∀ x, (a ^ r) x ∈ P.1 ↔ x ∈ P.1
def HurwitzGenusDropNoCusps : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ r : ℕ, r.Prime → ∀ a : L ≃ₐ[k] L, orderOf a = r →
    ∀ g g' : ℕ, IsGenus k L g → IsGenus k (IntermediateField.fixedField (Subgroup.zpowers a)) g' → 2 ≤ g' → g' < g
def FrattiniRigidityAnyCusps : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → ∀ Q ph, twFrob (l := l) (A := C.A) (S := S) Q ph →
  ∀ (a : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) (a₀ : C.L ≃ₐ[C.k] C.L), (∀ y, a (algebraMap _ _ y) = algebraMap _ _ (a₀ y)) →
    (∀ V ∈ S, ∀ x, a₀ x ∈ V.1 ↔ x ∈ V.1) → (∀ σ σ', twIsConj a σ σ' → σ⁻¹ * σ' ∈ frattiniSeries₂ _ l 3) → a₀ = 1
def DescentOfDiagonalNoCuspsOfParts : Prop := FiniteFunctionPairs → HighGenusFunctionPairs → DescentOfConstants → DescentOfDiagonalNoCusps
def FrameSeparationZeroOfParts : Prop := GeneralFamilyTypeFiniteness.AuxiliaryStatementSeventeen → TowerMapDescent → DescentOfDiagonalNoCusps → DescentOfClosures → DescentOfTowers → FrameSeparationAt 0
def FrattiniRigidityAnyCuspsOfParts : Prop := FrattiniRigidity → CurveAutomorphismFiniteOrder → PowerFixesPlace → FixesUnramifiedKummerClasses → QuotientGenusNoDrop → HurwitzGenusDropNoCusps → FrattiniRigidityAnyCusps
def ConclusionAllOfRigidityAnyCusps : Prop := FrattiniRigidityAnyCusps → ∀ n, ConclusionAt₂ n

end G
end PadicSections
