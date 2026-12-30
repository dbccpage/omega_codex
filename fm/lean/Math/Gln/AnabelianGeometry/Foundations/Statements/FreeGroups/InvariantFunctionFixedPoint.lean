import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.NonconstantTripod
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.LiftGroupProfinite
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def FixedPointOfInvariantSumOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → ∀ (β : MulAut H) (c : H) (Q : ℕ), Continuous β → l ∣ Q - 1 → 1 ≤ Q → (∀ i, β (x i) * (x i ^ Q)⁻¹ ∈ (commutator H).topologicalClosure) →
  (∀ (N : Subgroup H) [N.Normal], IsOpen (N : Set H) → (∀ h : H, β h ∈ N ↔ h ∈ N) → ∃ ν : H ⧸ N → ZMod l, (∑ᶠ q : H ⧸ N, ν q) = 1 ∧
    ∀ h : H, ν (QuotientGroup.mk (β h * c⁻¹)) = ν (QuotientGroup.mk h)) → ∃ y : H, c = y⁻¹ * β y
def IsPlaceFixingModification {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (s s' : HE.GK K →* RingAut (MarkedLineTower l a)) (c : HE.GK K → MarkedLineGaloisGroup l a) (δ : MarkedLineGaloisGroup l a) (I : Set (Fin n))
    (i t j : Fin n) : Prop := IsPuncturedLineSection l a s' ∧ Continuous c ∧ (∀ g : HE.GK K, c g ∈ CuspSubgroupOff l a (I \ {t}) ∧ (∀ y : MarkedLineTower l a, s g y = c g (s' g y)) ∧
    ∃ τ ∈ CuspSubgroupOff l a {i, t, j}, ∀ y : MarkedLineTower l a, s g (δ y) = τ (δ (s' g y))) ∧ ∀ (e : ℕ) (φ : MarkedLineTower l a), φ ^ l ^ e = Y3 l a i t j → δ φ = φ
def AuxiliaryStatementThirteen : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s → ∀ (I : Set (Fin n)) (i t j : Fin n) (x : Option (HE.Cl K)), D3 i t j → i ∈ I → j ∈ I → (x ∉ Set.range a ∨ x = a i) →
  FixesPlaceOfSubtower l a s (I \ {t}) x → FixesPlaceOfSubtower l a s {i, t, j} x → ∃ (s' : HE.GK K →* RingAut (MarkedLineTower l a)) (c : HE.GK K → MarkedLineGaloisGroup l a) (δ : MarkedLineGaloisGroup l a) (P : TowerPlaceOfMarkedLine l a), IsPlaceFixingModification l a s s' c δ I i t j ∧
    TowerPlaceLiesOverPoint l a x P ∧ ∀ (g : HE.GK K) (y : MarkedLineTower l a), s' g y ∈ P.1 ↔ y ∈ P.1
def InvariantFunctionFixedPointProperty : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s → ∀ (I : Set (Fin n)) (i t j : Fin n) (e : ℕ) (γ : HE.GK K) (s' : HE.GK K →* RingAut (MarkedLineTower l a)) (c : HE.GK K → MarkedLineGaloisGroup l a) (δ : MarkedLineGaloisGroup l a),
  D3 i t j → i ∈ I → t ∈ I → j ∈ I → IsPlaceFixingModification l a s s' c δ I i t j → HasFrobeniusDegree₃ p γ 0 → (∀ k ∈ I, D3 i k j → ∀ φ : MarkedLineTower l a, φ ^ l ^ e = Y3 l a i k j → s γ φ = φ) →
  (∃ φ : MarkedLineTower l a, φ ^ l ^ (e + 1) = Y3 l a i t j ∧ s γ φ ≠ φ) →
    ∃ (F : HE.GK K) (d : ℕ) (σ : MarkedLineGaloisGroup l a), 1 ≤ d ∧ HasFrobeniusDegree₃ p F d ∧ ∃ τ ∈ CuspSubgroupOff l a I, ∀ y : MarkedLineTower l a, s F (σ y) = τ (σ (s' F y))
def IntOf2 : Prop := InjectivityProperty → TruncatedMagnusAlgebra → FixedPointOfInvariantSumOne → AuxiliaryPrimeStatement₃
def TraceIntegralityReduction : Prop := LiftGroupProfinite → AuxiliaryStatementSeventeen → KummerCoverGroupFree → AuxiliaryStatementThirteen
def InvariantFunctionReduction : Prop := MoreConstantsStatement → WeightedCharacterStatement → LiftGroupProfinite → AuxiliaryStatementSeventeen → KummerCoverGroupFree → ProfiniteGroupProperty → AuxiliaryPrimeStatement₃ → InvariantFunctionFixedPointProperty
def NonconstantTripodSectionOfFixedPoint : Prop := AuxiliaryStatementThirteen → InvariantFunctionFixedPointProperty → EqualClassesModuloCusps → AuxiliaryStatementEleven

end PuncturedLineSections
end G
end PadicSections
