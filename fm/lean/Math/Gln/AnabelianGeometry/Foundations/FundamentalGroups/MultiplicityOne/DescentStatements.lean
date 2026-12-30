import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂ FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField

def MultiplicityOne₂.HasOnlyZeroAndOnlyPole {k L : Type} [Field k] [Field L] [Algebra k L] (P P₀ : HPlace k L) (f : L) : Prop :=
  f ≠ 0 ∧ ∀ V : HPlace k L, (f ∉ V.1 ↔ V = P₀) ∧ (f⁻¹ ∉ V.1 ↔ V = P)
def TowerMapDescent : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) Q (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), twFrob Q ph → ∀ P P₀ : HPlace C.k C.L, P ≠ P₀ → ∃ f, HasOnlyZeroAndOnlyPole P P₀ f
def FiniteFunctionPairs : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L →
    (∀ g : ℕ, IsGenus k L g → 1 ≤ g → ∀ (P₀ : HPlace k L) (N : ℕ), {P | ∃ f, HasOnlyZeroAndOnlyPole P P₀ f ∧ functionDegree₂ k L f ≤ N}.Finite) ∧
    (∀ (Y : Set (HPlace k L)), Y.Finite → ∀ P, P ∉ Y → ∀ (N : ℕ) (a : k), {f : L | (∀ V, V ∉ Y → f ∈ V.1) ∧ functionDegree₂ k L f ≤ N ∧
      (∀ V, V ∉ Y → f⁻¹ ∈ V.1) ∧ P.1.valuation (f - algebraMap k L a) < 1}.Finite) ∧
    (IsGenus k L 0 → ∀ P P₀ : HPlace k L, P ≠ P₀ → ∃ f, HasOnlyZeroAndOnlyPole P P₀ f ∧ IntermediateField.adjoin k {f} = ⊤)
def DescentOfConstants : Prop :=
  ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite → ∀ (o o' : MarkedFamilyMember F)
    (Th : LimIso F U (fun _ => o) (fun _ => o')), ∃ si : F.k ≃+* F.k, ∀ c, Th.thK (mk U fun _ => c) = mk U fun _ => si c
def DescentOfDiagonal : Prop :=
  ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite → ∀ (o o' : MarkedFamilyMember F)
    (Th : LimIso F U (fun _ => o) (fun _ => o')), 1 ≤ F.n → (∀ i (P P₀ : HPlace F.k (F.L i)), P ≠ P₀ → ∃ f, HasOnlyZeroAndOnlyPole P P₀ f) →
    ∃ th : F.L o.i ≃+* F.L o'.i, ∀ f (x : Th.D.Sf) (x' : Th.D'.Sf), Th.D.iota x = mk U (fun _ => f) →
      Th.th (algebraMap _ _ x) = algebraMap _ _ x' → Th.D'.iota x' = mk U fun _ => th f
def DescentOfClosures : Prop :=
  ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite → ∀ (o o' : MarkedFamilyMember F)
    (Th : LimIso F U (fun _ => o) (fun _ => o')), ∀ th : F.L o.i ≃+* F.L o'.i,
    (∀ f (x : Th.D.Sf) (x' : Th.D'.Sf), Th.D.iota x = mk U (fun _ => f) →
      Th.th (algebraMap _ _ x) = algebraMap _ _ x' → Th.D'.iota x' = mk U fun _ => th f) →
    ∃ ψ : F.A o.i ≃+* F.A o'.i, (∀ f, ψ (algebraMap _ _ f) = algebraMap _ _ (th f)) ∧
      ∀ a, ∃ y : Th.D.As, Th.D.J y = mk U (fun _ => a) ∧ Th.D'.J (Th.th y) = mk U fun _ => ψ a
def CurveAutomorphismFiniteOrder : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ a : L ≃ₐ[k] L,
    (∀ P : HPlace k L, (∀ x, a x ∈ P.1 ↔ x ∈ P.1) → IsOfFinOrder a) ∧
    (IsGenus k L 0 → ∀ P : Fin 3 → HPlace k L, Function.Injective P → (∀ i x, a x ∈ (P i).1 ↔ x ∈ (P i).1) → a = 1) ∧
    (IsOfFinOrder a → IsFunField k (IntermediateField.fixedField (Subgroup.zpowers a)))
def FixesUnramifiedKummerClasses : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (a : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) (a₀ : C.L ≃ₐ[C.k] C.L),
    (∀ y, a (algebraMap _ _ y) = algebraMap _ _ (a₀ y)) → (∀ σ σ', twIsConj a σ σ' → σ⁻¹ * σ' ∈ frattiniSeries₂ _ l 3) →
    ∀ f ∈ twU C.k C.L ∅ (l ^ 3), ∃ h : C.L, a₀ (f : C.L) = f * h ^ (l ^ 3)
def QuotientGenusNoDrop : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ l r : ℕ, l.Prime → (l : k) ≠ 0 → r.Prime → ∀ a : L ≃ₐ[k] L, orderOf a = r →
    (∀ f ∈ twU k L ∅ (l ^ 3), ∃ h : L, a (f : L) = f * h ^ (l ^ 3)) →
    ∀ g g' : ℕ, IsGenus k L g → IsGenus k (IntermediateField.fixedField (Subgroup.zpowers a)) g' → g ≤ g'
def HurwitzGenusDrop : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ r : ℕ, r.Prime → ∀ a : L ≃ₐ[k] L, orderOf a = r →
    ∀ P : HPlace k L, (∀ x, a x ∈ P.1 ↔ x ∈ P.1) →
    ∀ g g' : ℕ, IsGenus k L g → IsGenus k (IntermediateField.fixedField (Subgroup.zpowers a)) g' → 1 ≤ g' → g' < g
def FrattiniRigidityOfParts : Prop := CurveAutomorphismFiniteOrder → FixesUnramifiedKummerClasses → QuotientGenusNoDrop → HurwitzGenusDrop → FrattiniRigidity
def LayerPointCount : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) Q (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), twHypS S → twFrob Q ph →
  ∀ (Gb : Type) [Group Gb] [Finite Gb] (ν : towerGaloisGroup₂ C.k C.L C.A l S →* Gb), Function.Surjective ν → IsOpen (ν.ker : Set (towerGaloisGroup₂ C.k C.L C.A l S)) →
    (∀ σ σ', twIsConj ph σ σ' → ν σ' = ν σ) →
    ∀ (W : HPlace C.k C.L → towerPlace C.k C.L C.A l S) (gx : HPlace C.k C.L → towerGaloisGroup₂ C.k C.L C.A l S),
    (∀ x, x ∉ S → CurveTraceFormula.phFix ph x → CurveTraceFormula.lies (W x) x ∧ CurveTraceFormula.keeps ph (gx x) (W x)) → ∀ U : Subgroup Gb,
    ptStab (U.comap ν) ph ∧ Nat.card U * {V | V ∈ towerLayerFixedPlaces (U.comap ν) ph ∧ ¬ ptOverS (U.comap ν) V}.ncard =
      ∑ᶠ x ∈ {x | x ∉ S ∧ CurveTraceFormula.phFix ph x}, Nat.card {y : Gb // y⁻¹ * ν (gx x) * y ∈ U}
end G
end PadicSections
