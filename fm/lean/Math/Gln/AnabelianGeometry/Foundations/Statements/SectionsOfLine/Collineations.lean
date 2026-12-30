import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.CoordinateChange
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.Basic
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AbelianStatements

namespace PadicSections
namespace G
namespace SectionCollineations

open AffineCurveCorrespondences LineMinusPoints

noncomputable section

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev CurveWithAllPlacesRemoved (F : IntermediateField K (HE.Cl K)) : Cv K := ⟨F, Set.univ⟩
def IsInTowerOverField (L : IntermediateField K (HE.Cl K)) (t : HE.Cl K) : Prop := ∀ g ∈ GeometricProLKernelSet p l (CurveWithAllPlacesRemoved L), g t = t
def KummerClassPullsBack (C : Subgroup (HE.GK K × HE.GK K)) (u u' : HE.Cl K) (κ : ℤ_[l]) : Prop := ∃ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) ∧ (∀ q ∈ C, q.1 ∈ U → q.1 u' = u' ∧ q.2 u = u) ∧
  KummerCharactersAgreeLAdicPower p l (C ⊓ U.prod ⊤) u u' κ
def ForallFieldCorrespondence (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : IntermediateField K (HE.Cl K)) (_ : Subgroup (HE.GK K × HE.GK K)), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (F L : IntermediateField K (HE.Cl K)) (C : Subgroup (HE.GK K × HE.GK K)) (x : HE.Cl K), FiniteDimensional K F → FiniteDimensional K L →
    (⊥ : IntermediateField K (HE.Cl K)).toSubfield = SubfieldWithFiniteConstants p {x} 1 → Cor p l (CurveWithAllPlacesRemoved F) (CurveWithAllPlacesRemoved L) C → P p l K L C
def FiniteRamification₃ : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (a : ℕ) (y : HE.Cl K), FiniteDimensional K F → Y.IsAdmissibleCurve p a →
  IsTripodCoordinate p Y a y → Cor p l (CurveWithAllPlacesRemoved F) Y C → ∃ S : Set (ValuationSubring F), S.Finite ∧ Cor p l ⟨F, S⟩ Y C
def CorrespondenceComposition₂ : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y Z : Cv K) (C C₀ : Subgroup (HE.GK K × HE.GK K)), FiniteDimensional K X.F → FiniteDimensional K Y.F → Cor p l X Y C → Cor p l Y Z C₀ →
  ∃ C₁ : Subgroup (HE.GK K × HE.GK K), Cor p l X Z C₁ ∧ ∀ g h : HE.GK K, (g, h) ∈ C₁ ↔ ∃ g' : HE.GK K, (g, g') ∈ C ∧ (g', h) ∈ C₀
def LineOverBase : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (x : HE.Cl K) (a : ℕ) (T : Finset (HE.Cl K)), (⊥ : IntermediateField K (HE.Cl K)).toSubfield = SubfieldWithFiniteConstants p {x} 1 → 1 ≤ a → (∀ t ∈ T, t ^ p ^ a = t) → 2 ≤ T.card →
  ∃ Y : Cv K, Y.IsAdmissibleCurve p a ∧ Lin p Y a x T
def M0 : Prop := ForallFieldCorrespondence fun p l _ _ K _ _ L C => ∀ (A A' : Finset (HE.Cl K)) (a₀ : ℕ), 1 ≤ a₀ → (∀ u ∈ A, IsInTowerOverField p l L u) → ∃ (F' L' : IntermediateField K (HE.Cl K)) (a : ℕ), a₀ ∣ a ∧
  FiniteDimensional K F' ∧ FiniteDimensional K L' ∧ (∀ u ∈ A', u ∈ F') ∧ (∀ u ∈ A, u ∈ L') ∧ (∀ g ∈ F'.fixingSubgroup, ∃ g', (g, g') ∈ C) ∧ ∀ S₀ : Set (ValuationSubring L'), S₀.Finite →
    ∃ (S : Set (ValuationSubring L')) (S' : Set (ValuationSubring F')) (C' : Subgroup (HE.GK K × HE.GK K)), S₀ ⊆ S ∧ (⟨F', S'⟩ : Cv K).IsAdmissibleCurve p a ∧ (⟨L', S⟩ : Cv K).IsAdmissibleCurve p a ∧
      Cor p l ⟨F', S'⟩ ⟨L', S⟩ C' ∧ ∀ q ∈ C, q.1 ∈ F'.fixingSubgroup → q ∈ C'
def IsLinePullbackWithConstantBijection (C : Subgroup (HE.GK K × HE.GK K)) (y f : HE.Cl K) (κ : ℤ_[l]) : Prop := f ∉ HE.kSet (K := K) p ∧ InP p l κ ∧ ∃ c : HE.Cl K → HE.Cl K, c 0 = 0 ∧ c 1 = 1 ∧
  Set.BijOn c (HE.kSet (K := K) p) (HE.kSet (K := K) p) ∧ ∀ t ∈ HE.kSet (K := K) p, KummerClassPullsBack p l C (y - t) (f - c t) κ
def M1 : Prop := ForallFieldCorrespondence fun p l _ _ K _ _ L C => ∀ y : HE.Cl K, IsInTowerOverField p l L y → y ∉ HE.kSet (K := K) p → ∃ (f : HE.Cl K) (κ : ℤ_[l]), IsLinePullbackWithConstantBijection p l C y f κ
def GenericFibreOrderPrimePower : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → ∀ u ∈ ConstantFieldCompositum₄ p X, u ∉ HE.kSet (K := K) p → ∃ (i : ℕ) (B : Finset (HE.Cl K)), ∀ c ∈ HE.kSet (K := K) p, c ∉ B →
  ∀ w : ValuationSubring (HE.Cl K), w.valuation (u - c) < 1 → Og p X w (u - c) ((p : ℤ) ^ i)
def M2 : Prop := ForallFieldCorrespondence fun p l _ _ K _ _ L C => ∃ κ : ℤ_[l], ∀ y : HE.Cl K, IsInTowerOverField p l L y → y ∉ HE.kSet (K := K) p → ∃ f : HE.Cl K, IsLinePullbackWithConstantBijection p l C y f κ
def LinesToLines : Prop := ∀ (Ω : Type) [Field Ω] (k T : Subfield Ω) (R : Ω → Ω → Prop), k < T → (∀ y ∈ T, y ∉ k → Transcendental k y) →
  (∀ u u', R u u' → u ∈ T ∧ u ≠ 0 ∧ u' ≠ 0 ∧ (u ∈ k ↔ u' ∈ k) ∧ ∀ v v', R v v' → R (u / v) (u' / v')) → (∀ c ∈ k, ∀ c' ∈ k, c ≠ 0 → c' ≠ 0 → R c c') →
  (∀ y ∈ T, y ∉ k → ∃ f, R y f ∧ R (1 - y) (1 - f) ∧ ∀ b ∈ k, ∃ t ∈ k, R (y - t) (f - b)) →
  ∃ pi : T →+* Ω, ∀ (y : T) (f : Ω), (y : Ω) ∉ k → (pi y = f ↔ R y f ∧ R (1 - y) (1 - f))
def ExistsEquivariantClosureHom : Prop := ForallFieldCorrespondence fun p l _ _ K _ _ L C => ∃ pi : HE.Cl K →+* HE.Cl K, Eqv p l (CurveWithAllPlacesRemoved L) C pi
def CollineationFirstReduction : Prop := FiniteRamification₃ → CuspExponentStatement → CorrespondenceComposition₂ → LineOverBase → EpT → TaU → M0
def CollineationSecondReduction : Prop := CorrespondenceComposition₂ → LineOverBase → EpT → Kpr → PowerRelationTwoFunctions → KdE → K3a → M0 → M1
def CollineationThirdReduction : Prop := E2a → GenericFibreOrderPrimePower → M0 → M1 → M2
def EquivariantClosureHomReduction : Prop := LinesToLines → M2 → ExistsEquivariantClosureHom

end

end SectionCollineations
end G
end PadicSections
