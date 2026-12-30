import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.FiniteLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerActions.ContinuousActionStatements

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂

noncomputable section

section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (o : Fin n → ℕ) (s : HE.GK K → RingAut (MarkedLineTower l a)) (Γ : Subgroup (HE.GK K))
def OSh : Prop := IsOpen (Γ : Set (HE.GK K)) ∧ (∀ g ∈ Γ, LiesOverConstantAutomorphism l a (s g) g ∧ (∀ i, Option.map (⇑g) (a i) = a i) ∧ ∀ h ∈ Γ, ∃ σ ∈ OrbifoldRelations l a o, ∀ y, s (g * h) y = σ (s g (s h y))) ∧
  ∀ y : MarkedLineTower l a, (∀ σ ∈ OrbifoldRelations l a o, σ y = y) → IsOpen {g : HE.GK K | g ∈ Γ ∧ s g y = y}
def OBh : Prop := ∀ y, OLv p l a o y → (∃ P Γ', Γ' ≤ Γ ∧ OFx l a o s y P Γ') ∧
  ∀ P P' Γ', Γ' ≤ Γ → OFx l a o s y P Γ' → OFx l a o s y P' Γ' → ∃ σ ∈ OKy l a o y, OMv l a (⇑σ) P P'
def OKr (P : TowerPlaceOfMarkedLine l a) : Prop := ∀ g ∈ Γ, ∃ σ ∈ OrbifoldRelations l a o, ∀ z : MarkedLineTower l a, s g z ∈ P.1 ↔ σ z ∈ P.1
end
def SubgroupSectionFixesPlace : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => ∀ s Γ, OSh l a o s Γ → OBh p l a o s Γ → (∃ y, OLv p l a o y) → ∃ P : TowerPlaceOfMarkedLine l a, OKr l a o s Γ P ∧
  ∀ (P' : TowerPlaceOfMarkedLine l a) (Γ' : Subgroup (HE.GK K)), IsOpen (Γ' : Set (HE.GK K)) → Γ' ≤ Γ → OKr l a o s Γ' P' → ∃ σ ∈ OrbifoldRelations l a o, OMv l a (⇑σ) P P'
def OBy0 : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => ∀ s Γ, OSh l a o s Γ → OBh p l a o s Γ
def OLf : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a _ => ∀ g : HE.GK K, (∀ i, Option.map (⇑g) (a i) = a i) → ∃ θ : RingAut (MarkedLineTower l a), LiesOverConstantAutomorphism l a θ g
def OrbifoldTowerCurveFixesPlace : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => IsNonisotrivial p a → (∃ i, o i = 0) → (∀ i, l ∣ o i) →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] [IsAlgClosure L A] (t : L) (j : L →+* MarkedLineTower l a) S, OCv l a o t j S →
  ∀ s : HE.GK K →* RingAut (twT (HE.Cl K) L A l S), (∀ y, IsOpen {g : HE.GK K | s g y = y}) →
    (∀ (g : HE.GK K) (x : HE.Cl K), s g (algebraMap L _ (algebraMap _ L x)) = algebraMap L _ (algebraMap _ L (g x))) →
    ∃! W : towerPlace (HE.Cl K) L A l S, ∀ g y, s g y ∈ W.1 ↔ y ∈ W.1
def SubgroupSectionPlaceReduction : Prop := TowerGroupProperties → KummerCoverGroupFree → OLt → OSt → SCe → SHa → SPu → SPq → SubgroupSectionFixesPlace
def OrbifoldSectionPlaceOfSubgroup : Prop := OBy → SubgroupSectionFixesPlace → OrbifoldSectionFixesPlace
def OBy0Of : Prop := TowerGroupProperties → OEm → NonisotrivialContinuousTowerAction → OUl → OBy0
def OrbifoldTowerCurvePlaceReduction : Prop := TowerGroupProperties → OLf → OTw → OEx → OBy0 → SubgroupSectionFixesPlace → OrbifoldTowerCurveFixesPlace

end

end PuncturedLineSections
end G
end PadicSections
