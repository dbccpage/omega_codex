import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InnerAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
def GT' : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K K' : Type) [Field K] [Field K'] [Algebra K K'], IsGaloisTowerOverSubPadic p n K → IsGaloisTowerOverSubPadic p (n + 1) K ∧ ((⊤ : IntermediateField K K').FG → IsGaloisTowerOverSubPadic p n K') ∧
  ∃ (k : Type) (_ : Field k) (_ : Algebra k K), Algebra.IsAlgebraic k K ∧ ProPGrothendieck.IsSubPadic p k
def ForAllCurvesOverTower (n : ℕ) (T : ∀ (_ : ℕ) (_ : Set ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω), Set (ValuationSubring L) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C,
    p ≠ 2 → p ∈ P → IsGaloisTowerOverSubPadic p n K → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → T p P K Ω L C
def TowerCoveringProperty (n : ℕ) : Prop := ForAllCurvesOverTower n fun p P K Ω _ _ _ L C => ∀ (M : IntermediateField K Ω) (h : L ≤ M) D, M.FG → valuationSubringsOver h C ⊆ D → D.Finite → (∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p}) ∧ (HasInfiniteOuterImage₂ P L C → HasInfiniteOuterImage₂ P M D) ∧
  ∀ s : Ω ≃ₐ[L] Ω, (∀ u ∈ ProPGrothendieck.Ge L, (∀ x ∈ M, u x = x) → s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype) → ActsTriviallyOnProGroup P L C s ∧ (s ∈ ProPGrothendieck.Ge L → s ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype)
def TowerFiniteImageAutomorphism (n : ℕ) : Prop := ForAllCurvesOverTower n fun _ P K Ω _ _ _ L C => ¬ HasInfiniteOuterImage₂ P L C → ∀ s : Ω ≃ₐ[K] Ω, (∃ t ∈ L, Transcendental K t ∧ s t = t) → (∀ x, s x ∈ L ↔ x ∈ L) →
  (∀ V : ValuationSubring Ω, V.comap (algebraMap L Ω) ∈ C ↔ (V.comap (s : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C) → ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ ActsTriviallyOnProGroup P L C (θ.toRingEquiv * s.toRingEquiv)
def TowerInfiniteImageOnLevel (n : ℕ) : Prop := ForAllCurvesOverTower n fun p P K Ω _ _ _ L C => HasInfiniteOuterImage₂ P L C → ∃ M : IntermediateField K Ω, L ≤ M ∧ M.FG ∧ (∀ s ∈ NuS L C P, ∀ x ∈ M, s.1 x = x) ∧ (∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M ∅ {p}) ∧ HasInfiniteOuterImage₂ {p} M ∅
def TowerInfiniteImageOfTripod (n : ℕ) : Prop := ForAllCurvesOverTower n fun p P K _ _ _ _ L C => HasTripodInfiniteImage {p} K ∨ P = Set.univ ∧ MissesAlgebraicNumber K → HasInfiniteOuterImage₂ P L C
def TowerCompleteTargetOnePrime (n : ℕ) : Prop := ForAllMapsOverTower n fun p P c s _ i _ g => P = {p} → c → s → i → g
def TowerCompleteProPGeometric (n : ℕ) : Prop := ForAllMapsOverTower n fun p P c _ _ i _ g => P = {p} → c → i → g
def TowerInfiniteImageGeometric (n : ℕ) : Prop := ForAllMapsOverTower n fun _ _ _ _ _ i _ g => i → g
def TowerInductionImplications : Prop := GT' → (∀ n, TowerCoveringProperty n) ∧ ((∀ n, TowerCoveringProperty n) → TowerFiniteImageAutomorphism 0 ∧ (∀ n, (S0c → TowerCompleteTargetOnePrime n) ∧ (TowerCompleteTargetOnePrime n → TowerCompleteProPGeometric n) ∧ (TowerFiniteImageAutomorphism n → TowerInfiniteImageOnLevel n) ∧ (TowerInfiniteImageOnLevel n → TowerCompleteProPGeometric n → TowerInfiniteImageGeometric n) ∧ (TowerFiniteImageAutomorphism n → TowerInfiniteImageGeometric n → TowerFiniteImageAutomorphism (n + 1)) ∧ (FT → TowerFiniteImageAutomorphism n → TowerInfiniteImageOfTripod n)) ∧
  ((∀ n, TowerInfiniteImageGeometric n ∧ TowerInfiniteImageOfTripod n) → TowerMapsGeometric) ∧ (TowerMapsGeometric → S6))
end ProPGrothendieck.HyperbolicCurves
