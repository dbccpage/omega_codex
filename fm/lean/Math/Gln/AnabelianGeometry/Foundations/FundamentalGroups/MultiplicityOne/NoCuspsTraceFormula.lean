import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.StatementsAtCuspNumber
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.RanksFromCounts
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.SelfMapMatrix
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerStatements
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂ FrattiniFrame Matrix
def CuspGroupProcyclic : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → ∀ y ∈ S, ∀ W : towerPlace C.k C.L C.A l S,
    CurveTraceFormula.lies W y → Nonempty (Multiplicative ℤ_[l] ≃ₜ* twStab W) ∧
    ∀ σ, ∀ x ∈ twStab W, x ≠ 1 → σ * x * σ⁻¹ ∈ twStab W → σ ∈ twStab W
def CuspGroupProperty : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (F Z : Subgroup E), F.Normal → IsClosed (F : Set E) → Z ≤ F → Nonempty (Multiplicative ℤ_[l] ≃ₜ* Z) →
    (∀ f ∈ F, ∀ x ∈ Z, x ≠ 1 → f * x * f⁻¹ ∈ Z → f ∈ Z) → (∀ e, ∃ f ∈ F, ∀ x ∈ Z, f * e * x * (f * e)⁻¹ ∈ Z) →
    ∃ mu : E →* ℤ_[l], Continuous mu ∧ (∀ f ∈ F, mu f = 1) ∧
      ∀ e, ∀ w ∈ F, ∀ c ∈ Z, c ≠ 1 → ∀ Q : ℕ, e * c * e⁻¹ = w * c ^ Q * w⁻¹ → mu e = Q
def M1ChiAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (V : FramedCuspidalLevel C n Qm G), ∃ chi : G →* ℤ_[l], Continuous chi ∧
    ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → chi (V.π e) = Q
def M1ChiOf : Prop := WitnessBasicProperties → CuspExponent₂ → ChebotarevOnCurve → CuspGroupProcyclic → CuspGroupProperty → ∀ n, LevelStepAt n → M1ChiAt n
def MultiplicityOne₂.InvariantRows {l : ℕ} [Fact l.Prime] {F ι : Type} [Group F] [Fintype ι] [DecidableEq ι] (ρ : F →* Matrix ι ι ℤ_[l]) :
    Submodule ℤ_[l] (ι → ℤ_[l]) := ⨅ f, LinearMap.ker (vecMulLinear (ρ f - 1))
def MultiplicityOne₂.IsH2 {l : ℕ} [Fact l.Prime] {F ι : Type} [Group F] [Fintype ι] [DecidableEq ι] (ρ : F →* Matrix ι ι ℤ_[l])
    (Φ : Matrix ι ι ℤ_[l]) (c : ℤ_[l]) : Prop :=
  ∃ T : InvariantRows ρ →ₗ[ℤ_[l]] InvariantRows ρ, (∀ v, (T v).1 = v.1 ᵥ* Φ) ∧ c = LinearMap.trace ℤ_[l] _ T
def CuspGroupHomProperty : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E' E : Type) [Group E'] [TopologicalSpace E'] [CompactSpace E'] [Group E] [TopologicalSpace E]
    [T2Space E] (pr : E' →* E), Continuous pr → Function.Surjective pr → ∀ (H' : Subgroup E') (R : CongruenceRepresentation l H'),
    ∃ f ∈ TT l (H'.map pr), ∀ e, IsH2 (R.ρ.comp pr.ker.subtype) (R.a * R.ρ e) (f (pr e))
def LefschetzNoCusps : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (Q : ℕ) (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), S = ∅ → twHypS S →
    twFrob Q ph → ∀ α : MulAut (towerGaloisGroup₂ C.k C.L C.A l S), (∀ g, twIsConj ph g (α g)) →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : towerGaloisGroup₂ C.k C.L C.A l S →* Matrix ι ι ℤ_[l]) (a Φ : Matrix ι ι ℤ_[l]),
    Continuous ρ → IsUnit Φ → (∀ g, Φ * ρ g = ρ (α g) * Φ) → (∀ g, a * ρ g = ρ g * a) →
  ∀ c c₂, IsEulerTrace ρ α (a * Φ) c → IsH2 ρ (a * Φ) c₂ →
  ∀ (W : HPlace C.k C.L → towerPlace C.k C.L C.A l S) (gx : HPlace C.k C.L → towerGaloisGroup₂ C.k C.L C.A l S),
    (∀ x, x ∉ S → CurveTraceFormula.phFix ph x → CurveTraceFormula.lies (W x) x ∧ CurveTraceFormula.keeps ph (gx x) (W x)) →
    ∑ᶠ x ∈ {x : HPlace C.k C.L | x ∉ S ∧ CurveTraceFormula.phFix ph x}, trace (a * (ρ (gx x) * Φ)) = (Q : ℤ_[l]) * c + c₂
def LefschetzAtZeroOfParts : Prop := TowerBasicProperties → PadicFunctionSubalgebraStatement → MultiplicityOne₂.UniformSubgroupForRepresentations → CuspGroupHomProperty → EulerTraceTransport → LefschetzNoCusps → M1ChiAt 0 → LevelLefschetzAt 0
def EqualRanksNoCusps : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (Q : ℕ) (Gb : Type) [Group Gb] [Fintype Gb] [DecidableEq Gb]
    (S : Bool → Set (HPlace C.k C.L)) (ph : ∀ b, twT C.k C.L C.A l (S b) ≃+* twT C.k C.L C.A l (S b))
    (α : ∀ b, MulAut (towerGaloisGroup₂ C.k C.L C.A l (S b))) (ν : ∀ b, towerGaloisGroup₂ C.k C.L C.A l (S b) →* Gb)
    (lam : ∀ b, towerGaloisGroup₂ C.k C.L C.A l (S b) →* Matrix Gb Gb ℤ_[l]),
    (∀ b, twHypS (S b) ∧ S b = ∅ ∧ twFrob Q (ph b) ∧ (∀ g, twIsConj (ph b) g (α b g)) ∧
      Function.Surjective (ν b) ∧ IsOpen ((ν b).ker : Set (towerGaloisGroup₂ C.k C.L C.A l (S b))) ∧
      (∀ g, ν b (α b g) = ν b g) ∧ ∀ g, lam b g = pm l fun y => ν b g * y) →
    (∀ (u : Gb) (s : ℕ), 1 ≤ s → ∃ c, ∀ b, ∃ g, ν b g = u ∧
      IsEulerTrace (lam b) (MulAut.conj g * α b ^ s) (pm l fun y => u * y * u⁻¹) c) →
    ∀ U : Subgroup Gb, fixedLayerDegreeZeroTorsion C (S true) (U.comap (ν true)) = fixedLayerDegreeZeroTorsion C (S false) (U.comap (ν false))

def EqualRanksNoCuspsOfParts : Prop := TowerBasicProperties → FixedPlacesFinite → LefschetzNoCusps → LayerPointCount → RankOfPointCounts → EqualRanksNoCusps
def GameFromZeroRoundsOfParts : Prop := TowerBasicProperties → WitnessBasicProperties → CharacterIndependence₂ → EulerTraceTransport → AtomTraceFunctions → AuxiliaryStatementTwenty → EqualRanksNoCusps → SameTupleData → ∀ n₀, TowerGameFrom n₀ 0
def NumberFieldAllCuspsOfParts : Prop := HermiteFrobeniusOpenSubgroup → DeepMatchedSubgroups → WitnessBasicProperties → TowerGroupProLAnyCusps → Nf0SL2.Iso → ∀ n, MultiplicityOneAt n → MultiplicityOneNumberFieldAt n

end G
end PadicSections
