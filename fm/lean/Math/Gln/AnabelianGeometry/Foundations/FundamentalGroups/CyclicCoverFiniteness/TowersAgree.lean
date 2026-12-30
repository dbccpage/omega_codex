import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.GenusTwo
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

namespace PadicSections.G
open B HR MultiplicityOne₂ Fin1 FinH FrattiniFrame UltralimitFunctionField

def FinH.AutFixesPlace {k L : Type} [Field k] [Field L] [Algebra k L] (a : L ≃ₐ[k] L) (V : HPlace k L) : Prop := ∀ x, a x ∈ V.1 ↔ x ∈ V.1
def HurwitzFixedPlaces : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ l : ℕ, l.Prime → (l : k) ≠ 0 → ∀ a : L ≃ₐ[k] L, orderOf a = l →
    ∀ g g' : ℕ, IsGenus k L g → IsGenus k (IntermediateField.fixedField (Subgroup.zpowers a)) g' → {V | AutFixesPlace a V}.Finite ∧
      2 * (g : ℤ) - 2 = l * (2 * (g' : ℤ) - 2) + ((l : ℤ) - 1) * ({V | AutFixesPlace a V}.ncard : ℤ)
def CyclicCoverTowersAgree₂ : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ l : ℕ, l.Prime → (l : k) ≠ 0 → ∀ a : L ≃ₐ[k] L, orderOf a = l →
    ∀ V, AutFixesPlace a V → ∀ t, IsUnif V t → ∃ ζ : k, ζ ^ l = 1 ∧ ζ ≠ 1 ∧ V.1.valuation (a t / t - algebraMap k L ζ) < 1
def FunctionFieldTowerFirstLemma : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ l : ℕ, l.Prime → (l : k) ≠ 0 → ∀ a : L ≃ₐ[k] L, orderOf a = l →
    (∀ V, ¬ AutFixesPlace a V) → ∃ x ∈ twU k L ∅ l, ∃ ζ : k, ζ ≠ 1 ∧ a (x : L) = algebraMap k L ζ * x
def FunctionFieldTowerSecondLemma : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ l : ℕ, l.Prime → (l : k) ≠ 0 → ∀ a : L ≃ₐ[k] L, orderOf a = l →
    ∀ P : Fin 3 → HPlace k L, Function.Injective P → (∀ i, AutFixesPlace a (P i)) → ∃ x ∈ twU k L ∅ l, a (x : L) = x ∧
      ∃ D, IsDivOf k L (x : L) D ∧ ¬ (l : ℤ) ^ 2 ∣ D (P 0) ∧ (l : ℤ) ^ 2 ∣ D (P 1)
def FinH.IsStableLayer {l : ℕ} (C : Cv l) {S : Set (HPlace C.k C.L)} (ta : RingAut (twT C.k C.L C.A l S)) (Y : Type) [Field Y] [Algebra C.k Y] (ι : Y →+* twT C.k C.L C.A l S) (a : Y ≃ₐ[C.k] Y) : Prop :=
  IsFunField C.k Y ∧ (∀ c, ι (algebraMap _ _ c) = algebraMap C.L _ (algebraMap C.k C.L c)) ∧ (∀ y, ta (ι y) = ι (a y)) ∧
    orderOf a = l ∧ ∀ x ∈ twU C.k Y ∅ l, ∃ w, w ^ l = ι x
def StableLayerStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → ∀ (io : C.L ≃ₐ[C.k] C.L) (ta : RingAut (twT C.k C.L C.A l S)), orderOf io = l → TowerMapLiesOver C io ta → ta ^ l = 1 →
    IsStableLayer C ta C.L (algebraMap _ _) io ∧ (∀ W : Fin 3 → towerPlace C.k C.L C.A l S, Function.Injective W → ∃ (Y : Type) (_ : Field Y)
      (_ : Algebra C.k Y) (ι : _) (a : _) (P : Fin 3 → HPlace C.k Y), IsStableLayer C ta Y ι a ∧ Function.Injective P ∧
      ∀ i, (P i).1 = (W i).1.comap ι) ∧
    ((∀ (Y : Type) [Field Y] [Algebra C.k Y] (ι : Y →+* twT C.k C.L C.A l S) (a : Y ≃ₐ[C.k] Y), IsStableLayer C ta Y ι a → ∃ V, AutFixesPlace a V) → ∃ W : towerPlace C.k C.L C.A l S, CurveTraceFormula.keeps ta 1 W)
def TowerComparisonStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (ta : RingAut (twT C.k C.L C.A l S)) (Y : Type) [Field Y] [Algebra C.k Y] (ι : Y →+* twT C.k C.L C.A l S) (a : Y ≃ₐ[C.k] Y), IsStableLayer C ta Y ι a →
    (ta ^ l = 1 → ∃ V, AutFixesPlace a V) ∧ ∀ P : Fin 3 → HPlace C.k Y, Function.Injective P → (∀ i, AutFixesPlace a (P i)) →
    ∀ W W' : towerPlace C.k C.L C.A l S, CurveTraceFormula.keeps ta 1 W → CurveTraceFormula.keeps ta 1 W' → (P 0).1 = W.1.comap ι → (P 1).1 = W'.1.comap ι → False
def LiftsNoTwoTorsionUniformiserRoots : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → (∀ s : towerGaloisGroup₂ C.k C.L C.A l S, s ^ 2 = 1 → s = 1) ∧
    (∀ y ∈ S, ∀ W : towerPlace C.k C.L C.A l S, CurveTraceFormula.lies W y → ∀ t, IsUnif y t → ∃ w, W.1.valuation (w ^ l / algebraMap C.L _ t) = 1) ∧
    (∀ W : towerPlace C.k C.L C.A l S, ∃ y, CurveTraceFormula.lies W y) ∧ (∀ y, ∃ W : towerPlace C.k C.L C.A l S, CurveTraceFormula.lies W y) ∧
    (∀ y, y ∉ S → ∀ W : towerPlace C.k C.L C.A l S, CurveTraceFormula.lies W y → twStab W = ⊥) ∧
    (∀ y (W W' : towerPlace C.k C.L C.A l S), CurveTraceFormula.lies W y → CurveTraceFormula.lies W' y → ∃ d : towerGaloisGroup₂ C.k C.L C.A l S, ∀ x, d x ∈ W'.1 ↔ x ∈ W.1) ∧
    ∀ io : C.L ≃ₐ[C.k] C.L, (∀ V ∈ S, AutFixesPlace io V) → ∃ jt : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S, TowerMapLiesOver C io jt
def FinHTwoOf : Prop := CyclicCoverTowersAgree₂ → FunctionFieldTowerFirstLemma → FunctionFieldTowerSecondLemma → TowerComparisonStatement
def CurveMapFixedPlacesOf : Prop := HurwitzFixedPlaces → CyclicCoverTowersAgree₂ → StableLayerStatement → TowerComparisonStatement → LiftsNoTwoTorsionUniformiserRoots → CurveMapFixedPlaces
def RationalQuotientBranchNumberOf : Prop := HurwitzFixedPlaces → RationalQuotientBranchNumber
def FunctionFieldTowerThirdLemma : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → IsGenus k L 2 → ∃ x : L, functionDegree₂ k L x = 2
def FunctionFieldTowerFourthLemma : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → (2 : k) ≠ 0 → ∀ x : L, functionDegree₂ k L x = 2 →
    ∃ a : L ≃ₐ[k] L, orderOf a = 2 ∧ IsGenus k (IntermediateField.fixedField (Subgroup.zpowers a)) 0
def FinHG2Of : Prop := FunctionFieldTowerThirdLemma → FunctionFieldTowerFourthLemma → GenusTwoHyperelliptic
def LiftedAutomorphismStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → ∀ io jt, TowerMapLiesOver C io jt → ∀ α : MulAut (towerGaloisGroup₂ C.k C.L C.A l S), (∀ s, twIsConj jt s (α s)) →
    ((∀ χ : towerGaloisGroup₂ C.k C.L C.A l S →* Multiplicative (ZMod (l ^ 2)), IsOpen (χ.ker : Set (towerGaloisGroup₂ C.k C.L C.A l S)) →
        (∀ y ∈ S, ∀ W, CurveTraceFormula.lies W y → twStab W ≤ χ.ker) → ∀ s, ∏ i ∈ Finset.range l, χ ((α ^ i) s) = 1) ↔
      ∀ f ∈ twU C.k C.L ∅ (l ^ 2), ∃ h : C.L, ∏ i ∈ Finset.range l, (io ^ i) (f : C.L) = h ^ l ^ 2)
def FunctionFieldTowerFifthLemma : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ l : ℕ, l.Prime → (l : k) ≠ 0 → ∀ g : ℕ, IsGenus k L g → 1 ≤ g → ∀ a : L ≃ₐ[k] L, a ^ l = 1 →
    ((a ≠ 1 ∧ IsGenus k (IntermediateField.fixedField (Subgroup.zpowers a)) 0) ↔
      ∀ f ∈ twU k L ∅ (l ^ 2), ∃ h : L, ∏ i ∈ Finset.range l, (a ^ i) (f : L) = h ^ l ^ 2)
def FinHNz2Of : Prop := LiftedAutomorphismStatement → FunctionFieldTowerFifthLemma → GenusZeroQuotientCharacters
def QuotientCoordinate : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → ∀ l : ℕ, l.Prime → (l : k) ≠ 0 → ∀ a : L ≃ₐ[k] L, orderOf a = l → IsGenus k (IntermediateField.fixedField (Subgroup.zpowers a)) 0 →
  ∀ n, 3 ≤ n → ∀ lab : Fin n → HPlace k L, Function.Injective lab → (∀ i, AutFixesPlace a (lab i)) → ∃ (x : L) (b : Fin n → Option k),
    PtNorm b ∧ IntermediateField.adjoin k {x} = IntermediateField.fixedField (Subgroup.zpowers a) ∧ (∀ i V, GenusOneLevelSubgroup.ValIs V x (b i) ↔ V = lab i) ∧
    ∀ (th : L ≃+* L) (si : k ≃+* k), (∀ c, th (algebraMap _ _ c) = algebraMap _ _ (si c)) → (∀ y, th (a y) = a (th y)) →
      (∀ i y, th y ∈ (lab i).1 ↔ y ∈ (lab i).1) → th x = x ∧ ∀ i, (b i).map si = b i
def CyclicCoverTowersAgree : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (C : Cv l) (lab : Fin n → HPlace C.k C.L), 3 ≤ n → ∀ io : C.L ≃ₐ[C.k] C.L, orderOf io = l →
    (∀ V, AutFixesPlace io V → V ∈ Set.range lab) → ∀ (x : C.L) (b : Fin n → Option C.k), PtNorm b →
    IntermediateField.adjoin C.k {x} = IntermediateField.fixedField (Subgroup.zpowers io) → (∀ i V, GenusOneLevelSubgroup.ValIs V x (b i) ↔ V = lab i) →
    ∃ Th : MarkedLineTower l b ≃+* twT C.k C.L C.A l (Set.range lab), Th (tM l b) = algebraMap _ _ x ∧
      ∀ a, Th (cM l b a) = algebraMap C.L _ (algebraMap C.k C.L a)
def FinHD0TOf : Prop := QuotientCoordinate → CyclicCoverTowersAgree → TowerIsTowerOfLine

end PadicSections.G
