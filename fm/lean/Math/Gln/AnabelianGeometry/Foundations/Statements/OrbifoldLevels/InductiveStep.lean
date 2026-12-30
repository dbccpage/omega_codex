import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.Defs
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.AbelianQuotient

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (o : Fin n → ℕ)
def OCu (P : TowerPlaceOfMarkedLine l a) : Prop := ∃ i, o i = 0 ∧ TowerPlaceLiesOverPoint l a (a i) P
def OOr (P : TowerPlaceOfMarkedLine l a) : Prop := ∃ i, o i ≠ 0 ∧ TowerPlaceLiesOverPoint l a (a i) P
def OMv (θ : MarkedLineTower l a → MarkedLineTower l a) (P P' : TowerPlaceOfMarkedLine l a) : Prop := ∀ y : MarkedLineTower l a, θ y ∈ P'.1 ↔ y ∈ P.1
def OrbifoldRelations : Subgroup (MarkedLineGaloisGroup l a) := Ncl {σ : MarkedLineGaloisGroup l a | ∃ (i : Fin n) (P : TowerPlaceOfMarkedLine l a) (τ : MarkedLineGaloisGroup l a), TowerPlaceLiesOverPoint l a (a i) P ∧ τ ∈ twStab P ∧ σ = τ ^ o i}
def OSc (s : HE.GK K → RingAut (MarkedLineTower l a)) (S : Set (ValuationSubring K)) : Prop := (∀ g, LiesOverConstantAutomorphism l a (s g) g) ∧ (∀ g h, ∃ σ ∈ OrbifoldRelations l a o, ∀ y, s (g * h) y = σ (s g (s h y))) ∧
  (∀ y : MarkedLineTower l a, (∀ σ ∈ OrbifoldRelations l a o, σ y = y) → IsOpen {g : HE.GK K | s g y = y}) ∧ S.Finite ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g, HE.InertAt g u →
    ∀ σ : MarkedLineGaloisGroup l a, ∃ τ ∈ OrbifoldRelations l a o, ∀ y, s g (σ y) = τ (σ (s g y))
def OLv (y : MarkedLineTower l a) : Prop := CoordinateIsFunctionOf l a y ∧ (∀ σ ∈ OrbifoldRelations l a o, σ y = y) ∧ (∀ P : TowerPlaceOfMarkedLine l a, ¬ OCu l a o P → P.1.valuation y = 1 ∧ P.1.valuation (1 - y) = 1) ∧
  ∃ (P : TowerPlaceOfMarkedLine l a) (w : HE.Cl K), OCu l a o P ∧ w ∉ HE.kSet (K := K) p ∧ P.1.valuation (y - cM l a w) < 1
def OKy (y : MarkedLineTower l a) : Subgroup (MarkedLineGaloisGroup l a) := (Subgroup.closure {σ : MarkedLineGaloisGroup l a | σ y = y ∧ ∃ P : TowerPlaceOfMarkedLine l a, OOr l a o P ∧ σ ∈ twStab P}).topologicalClosure
def OFx (s : HE.GK K → RingAut (MarkedLineTower l a)) (y : MarkedLineTower l a) (P : TowerPlaceOfMarkedLine l a) (Γ : Subgroup (HE.GK K)) : Prop := IsOpen (Γ : Set (HE.GK K)) ∧
  ∀ g ∈ Γ, s g y = y ∧ ∃ σ ∈ OKy l a o y, ∀ z : MarkedLineTower l a, s g z ∈ P.1 ↔ σ z ∈ P.1
end
def ForallOrbifoldMarking (Q : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (_ : Fin n → Option (HE.Cl K)) (_ : Fin n → ℕ), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (o : Fin n → ℕ), 3 ≤ n → PtNorm a → Q p l K n a o
def OrbifoldSectionFixesPlace : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => Fxa a → ∀ s S, OSc l a o s S → (∃ y, OLv p l a o y) →
  ∃ P : TowerPlaceOfMarkedLine l a, ∀ g : HE.GK K, ∃ σ ∈ OrbifoldRelations l a o, ∀ z : MarkedLineTower l a, s g z ∈ P.1 ↔ σ z ∈ P.1
def ScH {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (Γ : Subgroup (HE.GK K)) (s : Γ →* RingAut (MarkedLineTower l a)) : Prop := IsOpen (Γ : Set (HE.GK K)) ∧
  (∀ y, IsOpen {g : Γ | s g y = y}) ∧ ∀ g : Γ, LiesOverConstantAutomorphism l a (s g) g.1 ∧ ∀ i, Option.map (⇑g.1) (a i) = a i
def OBo : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a _ => IsNonisotrivial p a → ∀ Γ s, ScH l a Γ s → ∀ S : Set (ValuationSubring K), S.Finite → (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
  ∀ g : Γ, HE.InertAt g.1 u → ∀ (σ : MarkedLineGaloisGroup l a) (y : MarkedLineTower l a), s g (σ y) = σ (s g y)) → ∃ P : TowerPlaceOfMarkedLine l a, ∀ g : Γ, OMv l a (⇑(s g)) P P
def OUl : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a _ => IsNonisotrivial p a → ∀ Γ s, ScH l a Γ s → ∀ P P' : TowerPlaceOfMarkedLine l a, (∀ g : Γ, OMv l a (⇑(s g)) P P ∧ OMv l a (⇑(s g)) P' P') → P = P'
def OEm : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => ∀ y, CoordinateIsFunctionOf l a y → (∀ P : TowerPlaceOfMarkedLine l a, ¬ OCu l a o P → P.1.valuation y = 1 ∧ P.1.valuation (1 - y) = 1) →
  ∃ (n' : ℕ) (a' : Fin n' → Option (HE.Cl K)) (ι : MarkedLineTower l a' →+* MarkedLineTower l a), 3 ≤ n' ∧ PtNorm a' ∧ ι (tM l a') = y ∧ (∀ x, ι (cM l a' x) = cM l a x) ∧
    (∀ w, w ∈ FiniteMarkedPoints a' ↔ ∃ P : TowerPlaceOfMarkedLine l a, OCu l a o P ∧ P.1.valuation (y - cM l a w) < 1) ∧ (∀ z, z ∈ ι.range ↔ ∀ σ ∈ OKy l a o y, σ z = z) ∧
    (∀ τ : MarkedLineGaloisGroup l a', ∃ σ : MarkedLineGaloisGroup l a, ∀ z, σ (ι z) = ι (τ z)) ∧ (∀ P' : TowerPlaceOfMarkedLine l a', ∃ P : TowerPlaceOfMarkedLine l a, P.1.comap ι = P'.1) ∧
    ∀ P₁ P₂ : TowerPlaceOfMarkedLine l a, P₁.1.comap ι = P₂.1.comap ι ↔ ∃ σ ∈ OKy l a o y, OMv l a (⇑σ) P₁ P₂
def OBy : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => Fxa a → ∀ s S, OSc l a o s S → ∀ y, OLv p l a o y → (∃ P Γ, OFx l a o s y P Γ) ∧
  ∀ P P' Γ, OFx l a o s y P Γ → OFx l a o s y P' Γ → ∃ σ ∈ OKy l a o y, OMv l a (⇑σ) P P'
def OLt : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => ∀ (R : Subgroup (MarkedLineGaloisGroup l a)) [R.Normal], R = OrbifoldRelations l a o → ∀ y, OLv p l a o y → ∃ (D : OrbifoldLevel (MarkedLineGaloisGroup l a ⧸ R)) (W : Fin D.m → TowerPlaceOfMarkedLine l a), D.Fr l ∧
  (∀ σ : MarkedLineGaloisGroup l a, (σ : MarkedLineGaloisGroup l a ⧸ R) ∈ D.U ↔ σ y = y) ∧ D.K = (OKy l a o y).map (QuotientGroup.mk' R) ∧ (∀ r, D.x r ≠ 1 ∧ (D.o r ≠ 0 → OOr l a o (W r) ∧
    ∀ h : MarkedLineGaloisGroup l a ⧸ R, h ∈ Subgroup.zpowers (D.x r : MarkedLineGaloisGroup l a ⧸ R) ↔ ∃ σ ∈ twStab (W r), σ y = y ∧ h = σ)) ∧
  (∀ P : TowerPlaceOfMarkedLine l a, OOr l a o P → (∀ σ ∈ twStab P, σ y = y → σ ∈ R) ∨ ∃ (r : Fin D.m) (σ : MarkedLineGaloisGroup l a), D.o r ≠ 0 ∧ σ y = y ∧ OMv l a (⇑σ) (W r) P) ∧
  ∀ P : TowerPlaceOfMarkedLine l a, OCu l a o P → ∀ σ ∈ twStab P, σ ∈ OKy l a o y → σ = 1
def OSt : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => ∀ y, OLv p l a o y → ∀ P : TowerPlaceOfMarkedLine l a, OOr l a o P → (∃ σ ∈ twStab P, σ y = y ∧ σ ∉ OrbifoldRelations l a o) → ∃ y', OLv p l a o y' ∧
  (∀ σ : MarkedLineGaloisGroup l a, σ y' = y' → σ y = y) ∧ ∀ (P' : TowerPlaceOfMarkedLine l a) (ρ : MarkedLineGaloisGroup l a), ρ y = y → OMv l a (⇑ρ) P P' → ∃ σ ∈ twStab P', σ y = y ∧ σ y' ≠ y'
def SCe : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ D : OrbifoldLevel H, D.Fr l → ∀ i, D.o i ≠ 0 → D.x i ≠ 1 → ∀ u ∈ D.U, u * (D.x i : H) * u⁻¹ = D.x i → u ∈ D.K
def SHa : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (m : ℕ) (x : Fin m → H), Dense ((Subgroup.closure (Set.range x) : Subgroup H) : Set H) → ∀ b : MulAut H, Continuous b →
  (∀ h : H, b h * h⁻¹ ∈ NUs l H) → ∀ N : Subgroup H, N.Normal → IsOpen (N : Set H) → ∃ k : ℕ, ∀ h : H, (b ^ l ^ k) h * h⁻¹ ∈ N
def SPq : Prop := ForallGroupActionSetting fun l _ H _ _ _ Γ _ _ β c => ∀ (D : OrbifoldLevel H) Γ', D.Fr l → SNo β D → SKp β c D Γ' → ∀ k ∈ D.K, ∀ k' ∈ D.K,
  (∀ γ ∈ Γ', β γ (k * D.f) * c γ = k * D.f ∧ β γ (k' * D.f) * c γ = k' * D.f) → k = k'
def OrbifoldStepOfSectionFixesPlace : Prop := SectionFixesPlace → OBo
def OrbifoldStepOfKummerCover : Prop := TowerGroupProperties → KummerCoverGroupFree → WeightsOnOpenSubgroup → TripodProfiniteGroupLemma → SectionKeepingSubfield → OUl
def OEmOf : Prop := TowerGroupProperties → OEm
def OByOf : Prop := TowerGroupProperties → OEm → OBo → OUl → OBy
def OLtOf : Prop := TowerGroupProperties → KummerCoverGroupFree → OEm → OLt
def OStOf : Prop := TowerGroupProperties → OSt
def OrbifoldInductiveStepReduction : Prop := SCa → SUq → SPq
def OrbifoldSectionPlaceReduction : Prop := TowerGroupProperties → KummerCoverGroupFree → OBy → OLt → OSt → SCe → SHa → SPu → SPq → OrbifoldSectionFixesPlace

end

end PuncturedLineSections
end G
end PadicSections
