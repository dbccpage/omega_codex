import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.DualCharacterBasis
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.InvariantFunctionFixedPoint
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def DualCharactersAbelianization : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → (∀ (r s : Fin m) (f : H), f * x r * f⁻¹ ∈ (Subgroup.zpowers (x s)).topologicalClosure → r = s) ∧
  ∀ h : H, (∀ (r : Fin m) (e : ℕ), ∃ χ : H →* Multiplicative (ZMod (l ^ e)), IsOpen (χ.ker : Set H) ∧ orderOf (χ (x r)) = l ^ e ∧ (∀ s, s ≠ r → χ (x s) = 1) ∧ χ h = 1) → h ∈ (commutator H).topologicalClosure
def CocycleTrivialOfAbelianization : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (Kb : Subgroup Γ) (F : Γ) (Q : ℕ) (α : Γ →* MulAut H) (c : Γ → H),
  (∀ g : Γ, Continuous (α g)) → Continuous c → (∀ g h : Γ, c (g * h) = c g * α g (c h)) → (∀ γ ∈ Kb, F * γ * F⁻¹ ∈ Kb ∧ c γ ∈ (commutator H).topologicalClosure ∧ ∀ i, α γ (x i) * (x i)⁻¹ ∈ (commutator H).topologicalClosure) →
  2 ≤ Q → (∀ i, α F (x i) * (x i ^ Q)⁻¹ ∈ (commutator H).topologicalClosure) →
  (∀ (r : ℕ) (e : Γ → ℤ_[l]), 2 ≤ r → ContinuousOn e (Kb : Set Γ) → (∀ γ ∈ Kb, (∀ δ ∈ Kb, e (γ * δ) = e γ + e δ) ∧ e (F * γ * F⁻¹) = (Q : ℤ_[l]) ^ r * e γ) → ∀ γ ∈ Kb, e γ = 0) →
  c F = 1 → ∀ g : Γ, g * F * g⁻¹ * F⁻¹ ∈ Kb → c g = 1
def CoordinateIsFunctionOf {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (y : MarkedLineTower l a) : Prop := tM l a ∈ Subfield.closure (insert y (Set.range (cM l a)))
def ExistsTripodCoordinates : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → ∀ i t j : Fin n, D3 i t j → Y3 l a i t j ∈ UnitsOffCusps l a ∧ CoordinateIsFunctionOf l a (Y3 l a i t j) ∧ 1 - Y3 l a i t j = Y3 l a t i j ∧ Y3 l a j t i = (Y3 l a i t j)⁻¹ ∧
  (∀ σ : MarkedLineGaloisGroup l a, σ (Y3 l a i t j) = Y3 l a i t j) ∧ (Fxa a → ∀ (θ : RingAut (MarkedLineTower l a)) (g : HE.GK K), LiesOverConstantAutomorphism l a θ g → θ (Y3 l a i t j) = Y3 l a i t j) ∧
  (∃ v : HE.Cl K, v ≠ 0 ∧ MarkedPointLinearFactor l a j ≠ 0 ∧ MarkedPointLinearFactor l a i = cM l a v * Y3 l a i t j * MarkedPointLinearFactor l a j) ∧ ∀ P : TowerPlaceOfMarkedLine l a, TowerPlaceLiesOverPoint l a (a i) P ↔ P.1.valuation (Y3 l a i t j) < 1
def ValuesTameInertiaRoots : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → (∀ (e : ℕ) (ζ : MarkedLineTower l a), ζ ^ l ^ e = 1 → ζ ∈ Set.range (cM l a)) ∧ ∀ P : TowerPlaceOfMarkedLine l a, (∀ y ∈ P.1, ∃ w : HE.Cl K, P.1.valuation (y - cM l a w) < 1) ∧
  (∀ σ ∈ twStab P, (∀ (e : ℕ) (φ : MarkedLineTower l a), P.1.valuation φ = 1 → σ (φ ^ l ^ e) = φ ^ l ^ e → σ φ = φ) ∧ ∀ (θ : RingAut (MarkedLineTower l a)) (g : HE.GK K) (d : ℕ), LiesOverConstantAutomorphism l a θ g → HasFrobeniusDegree₃ p g d →
    (∀ y : MarkedLineTower l a, θ y ∈ P.1 ↔ y ∈ P.1) → ∀ y : MarkedLineTower l a, θ (σ y) = (σ ^ p ^ d) (θ y)) ∧ ∀ y : MarkedLineTower l a, CoordinateIsFunctionOf l a y → P.1.valuation y < 1 →
    (∀ P' : TowerPlaceOfMarkedLine l a, P'.1.valuation y < 1 → ∃ σ : MarkedLineGaloisGroup l a, σ y = y ∧ ∀ z : MarkedLineTower l a, σ z ∈ P'.1 ↔ z ∈ P.1) ∧
    (∀ (e : ℕ) (φ ζ : MarkedLineTower l a), φ ^ l ^ e = y → ζ ^ l ^ e = 1 → ∃ σ ∈ twStab P, σ φ = ζ * φ) ∧
    (y ∈ UnitsOffCusps l a → ∀ σ ∈ twStab P, (∀ (e : ℕ) (φ : MarkedLineTower l a), φ ^ l ^ e = y → σ φ = φ) → σ = 1)
def RestrictionToTripod : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → ∀ (i t j : Fin n) (ι : TT p l K →+* MarkedLineTower l a), D3 i t j → IsTripodTowerEmbedding p l a (Y3 l a i t j) ι →
  ∃ ρ : MarkedLineGaloisGroup l a →* (TT p l K ≃ₐ[RatFunc (kF (K := K) p)] TT p l K), (∀ (σ : MarkedLineGaloisGroup l a) (u : TT p l K), ι (ρ σ u) = σ (ι u)) ∧ Function.Surjective ρ ∧ ρ.ker = CuspSubgroupOff l a {i, t, j} ∧
    ∀ P : TowerPlaceOfMarkedLine l a, TowerPlaceLiesOverPoint l a (a i) P → ∀ τ : TT p l K ≃ₐ[RatFunc (kF (K := K) p)] TT p l K, (∀ u : TT p l K, ι (τ u) ∈ P.1 ↔ ι u ∈ P.1) → ∃ σ ∈ twStab P, ρ σ = τ
def TowerGroupProperties : Prop := LiftGroupProfinite ∧ AuxiliaryStatementSeventeen ∧ SUnitRootsInTower ∧ ExistsTripodCoordinates ∧ ValuesTameInertiaRoots ∧ DualCharactersAbelianization ∧ BasisOfDualCharacters
def CocycleTrivialityReduction : Prop := TripodProfiniteGroupLemma → CocycleTrivialOfAbelianization
def TameInertiaRootsReduction : Prop := AuxiliaryStatementSeventeen → SUnitRootsInTower → ExistsTripodCoordinates → ValuesTameInertiaRoots
def RestrictionToTripodReduction : Prop := TowerGroupProperties → KummerCoverGroupFree → ProfiniteGroupProperty → RestrictionToTripod
def KummerCoverGroupFreeOfTowerGroup : Prop := TowerGroupProperties → KummerCoverGroupFreeOfDualBasis
def EqualClassesModCuspsOfCocycle : Prop := TowerGroupProperties → MoreConstantsStatement → WeightedCharacterStatement → KummerCoverGroupFree → ProfiniteGroupProperty → CocycleTrivialOfAbelianization → EqualClassesModuloCusps
def NonconstantTripodOfRestriction : Prop := TowerGroupProperties → RestrictionToTripod → NonconstantTripodReduction
def AbelianQuotientFirstReduction : Prop := TowerGroupProperties → TraceIntegralityReduction
def AbelianQuotientSecondReduction : Prop := TowerGroupProperties → InvariantFunctionReduction
def NonconstantTripodSectionOfTowerGroup : Prop := TowerGroupProperties → NonconstantTripodSectionOfFixedPoint
def SectionFixesPlaceOfTowerGroup : Prop := TowerGroupProperties → SectionFixesPlaceReduction

end PuncturedLineSections
end G
end PadicSections
