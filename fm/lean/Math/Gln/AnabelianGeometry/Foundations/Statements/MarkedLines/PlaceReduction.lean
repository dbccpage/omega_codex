import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.LiftWithoutPlace
import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.Main
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Defs
import Gln.AnabelianGeometry.Foundations.Statements.Sections.PointedIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.UnramifiedCovers
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

section
variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (X : Cv K)
abbrev AdjoinOverConstants (T : Set (HE.Cl K)) : IntermediateField (kF (K := K) p) (HE.Cl K) := IntermediateField.adjoin _ (T ∪ (X.F : Set (HE.Cl K)))
def hq (x : HE.Cl K) : ℚ := (ht (kF (K := K) p) (⟨x, IntermediateField.subset_adjoin _ _ (Or.inl rfl)⟩ : AdjoinOverConstants p X {x}) : ℚ) / ((AdjoinOverConstants p X ∅).relfinrank (AdjoinOverConstants p X {x}) : ℚ)
def IsTameUnramifiedAtGoodPlaces (x : HE.Cl K) : Prop := IsSeparable X.F x ∧ ∀ w (i : X.G), w ≠ ⊤ → HE.InertAt i.1 w → (Gd X.F X.S w ∨ ∀ z, ∃ e : ℕ, (i.1 ^ p ^ e) z = z) → i.1 x = x
end
section
variable {K : Type} [Field K] (p : ℕ) {A : AmbientTower₂ K} (L : MarkedLine₂ A) (m : ValuationSubring A.T)
def _root_.PadicSections.G.Sa.MarkedLine₂.IsSpecialTowerPlaceOver (v : Option (HE.Cl K)) : Prop := v.elim (VanishesLessThanConstants A.c m (L.y : A.T)⁻¹) fun x => A.c x ∈ m ∧ VanishesLessThanConstants A.c m (L.y - A.c x)
def _root_.PadicSections.G.Sa.MarkedLine₂.MarkedPointsReduceToTwoPowerDegree (v : Option (HE.Cl K)) : Prop := ∀ x, x ∈ FiniteMarkedPoints L.a ∨ v = some x → ∃ z, IsTwoPowerDegreeConstant p z ∧ m.valuation (A.c (x - z)) < 1
def _root_.PadicSections.G.Sa.MarkedLine₂.PreservesPlace (σ : RingAut L.M) : Prop := ∀ f : L.M, ((σ f : L.M) : A.T) ∈ m ↔ (f : A.T) ∈ m
def _root_.PadicSections.G.Sa.MarkedLine₂.IsReductionCompatiblePlace (P : ValuationSubring A.T) : Prop := A.IsPlaceOverConstants₃ P ∧ (L.y : A.T) ∈ P ∧ ∀ f ∈ L.M, ∀ x, IsIntegral (Subring.closure ((A.c.range ∩ m : Set A.T) ∪ {(L.y : A.T)})) f → A.HasValueAtPlace₇ P f (some x) →
  m.valuation (f - A.c x) < 1
end
def HeightGaloisInvariance : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → (∀ g ∈ X.G, ∀ x, hq p X (g x) = hq p X x) ∧ ∀ E : IntermediateField (kF (K := K) p) (HE.Cl K), AdjoinOverConstants p X ∅ ≤ E → (AdjoinOverConstants p X ∅).relfinrank E ≠ 0 →
  IsFunField (kF (K := K) p) E ∧ ∀ x : E, (ht (kF (K := K) p) x : ℚ) = hq p X x * (AdjoinOverConstants p X ∅).relfinrank E
def UniformCurveConstant : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => p ≠ 2 → ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite → ∃ χ : ℕ, ∀ E : IntermediateField (kF (K := K) p) (HE.Cl K), AdjoinOverConstants p X ∅ ≤ E → (AdjoinOverConstants p X ∅).relfinrank E ≠ 0 → (∀ x ∈ E, IsTameUnramifiedAtGoodPlaces p X x) →
  ∃ (D : Derivation (kF (K := K) p) E E) (c : _) (S : Finset _), IsDerivationPoleBound _ D c ∧ ch _ c S = χ * (AdjoinOverConstants p X ∅).relfinrank E ∧ ∀ (w : ValuationSubring (HE.Cl K)) V, w.comap (algebraMap E _) = V.1 → (V ∈ S ↔ ¬ Gd X.F X.S w)
def Cmp : Prop := ForallMarkedLine fun p _ K _ _ A L => L.IsAdmissibleLine p → ∀ (x x' : HE.Cl K) (j : ℕ), L.IsProperPoint x → L.IsProperPoint x' → IsSeparable A.X.F (x ^ p ^ j) → IsSeparable A.X.F (x' ^ p ^ j) → (p : ℚ) ^ j * (hq p A.X x + hq p A.X x') < 1 → x = x'
def SpecializationUpCovers : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (L' : MarkedLine₂ A) m v, L'.B → L.Cov L' → PointsDistinctAtPlace L.a (m.comap A.c) → L.IsSpecialTowerPlaceOver m v → PointsDistinctAtPlace L'.a (m.comap A.c) ∧ ∃ v', L'.IsSpecialTowerPlaceOver m v' ∧ (L.MarkedPointsReduceToTwoPowerDegree p m v → L'.MarkedPointsReduceToTwoPowerDegree p m v')
def StabilizerNontrivialIffMarked : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ m v, PointsDistinctAtPlace L.a (m.comap A.c) → L.IsSpecialTowerPlaceOver m v → ((∃ σ ∈ L.P, σ ≠ 1 ∧ L.PreservesPlace m σ) ↔ ∃ i, L.IsSpecialTowerPlaceOver m (L.a i)) ∧ ∀ m' v', m'.comap A.c = m.comap A.c → L.IsSpecialTowerPlaceOver m' v' →
  (∃ σ ∈ L.P, σ ≠ 1 ∧ L.PreservesPlace m σ ∧ L.PreservesPlace m' σ) ∨ ((∀ i, ¬ L.IsSpecialTowerPlaceOver m (L.a i)) ∧ ∀ L' : MarkedLine₂ A, L'.B → L.Cov L' → ∀ z, L'.IsSpecialTowerPlaceOver m z → L'.IsSpecialTowerPlaceOver m' z) → ∀ f ∈ L.M, f ∈ m' ↔ f ∈ m
def SpecialTowerOfProperCurve : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (w : ValuationSubring A.T) (F : A.X.G) (d : ℕ) (J : Finset L.M), PointsDistinctAtPlace L.a (w.comap A.c) → (∀ x, A.c x ∈ w → w.valuation (L.y - A.c x) = 1) → F ∈ L.G → HE.Fr p F.1 (w.comap A.c) d →
  ∃ (C : MultiplicityOne₂.Cv 2) (res : w.comap L.M.subtype →+* twT C.k C.L C.A 2 ∅) (U : Subgroup (RingAut L.M)) (β : U ≃* towerGaloisGroup₂ C.k C.L C.A 2 ∅) (ph : RingAut (twT C.k C.L C.A 2 ∅)) (N : ℕ) (J' : Finset L.M), CharP C.k p ∧ twHypS (∅ : Set (HPlace C.k C.L)) ∧
    Function.Surjective res ∧ (∀ x, res x = 0 ↔ w.valuation ((x : L.M) : A.T) < 1) ∧ J ⊆ J' ∧ (∀ σ, σ ∈ U ↔ σ ∈ L.P ∧ ∀ f ∈ J', σ f = f) ∧ (∀ σ ∈ L.P, L.PreservesPlace w σ ∧ ∀ f ∈ J', σ f ∈ J') ∧
    (∀ (σ : U) (x y : w.comap L.M.subtype), (y : L.M) = σ.1 (x : L.M) → res y = β σ (res x)) ∧ (∀ z, (∃ x : w.comap L.M.subtype, ((x : L.M) : A.T) ∈ A.c.range ∧ res x = z) ↔ ∃ c : C.k, algebraMap C.L _ (algebraMap _ C.L c) = z) ∧
    1 ≤ N ∧ twFrob (p ^ (d * N)) ph ∧ ∀ x y : w.comap L.M.subtype, ((y : L.M) : A.T) = A.s (F ^ N) (x : L.M) → res y = ph (res x)
def Sep : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ m m' v v' (F : A.X.G) (d : ℕ), PointsDistinctAtPlace L.a (m.comap A.c) → m'.comap A.c = m.comap A.c → L.IsSpecialTowerPlaceOver m v → L.IsSpecialTowerPlaceOver m' v' → F ∈ L.G → HE.Fr p F.1 (m.comap A.c) d →
  (∀ f ∈ L.M, (A.s F f ∈ m ↔ f ∈ m) ∧ (A.s F f ∈ m' ↔ f ∈ m')) → L.MarkedPointsReduceToTwoPowerDegree p m v ∨ (∃ i, L.IsSpecialTowerPlaceOver m (L.a i)) → ∀ f ∈ L.M, f ∈ m' ↔ f ∈ m
def Rdx : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ P (x : HE.Cl K) (u : ValuationSubring (HE.Cl K)), PointsDistinctAtPlace L.a u → A.IsPlaceOverConstants₃ P → A.HasValueAtPlace₇ P L.y (some x) → x ∈ u → ∃ m, m.comap A.c = u ∧ L.IsSpecialTowerPlaceOver m (some x) ∧ L.IsReductionCompatiblePlace m P ∧
  ∀ m' z, m'.comap A.c = u → L.IsSpecialTowerPlaceOver m' (some z) → L.IsReductionCompatiblePlace m' P → ∀ f ∈ L.M, f ∈ m' ↔ f ∈ m
def OpenSubgroupPlaceReduces : Prop := ForallMarkedLine fun p _ K _ _ A L => L.IsAdmissibleLine p → ∀ (H : Subgroup A.X.G) P, IsOpen (H : Set A.X.G) → L.IsPlaceKeptBySet H P → ∀ g, L.IsReductionPlaceForElement g P
def UniformCurveConstantReduction : Prop := PlacesBasicProperties → DerivationExistsAndKernel → TameUnramifiedOffFinite → HeightGaloisInvariance → UniformCurveConstant
def CmpOf : Prop := PlacesBasicProperties → PrincipalDivisorDegreeZero₇ → CrossRatioHeightBound → HeightGaloisInvariance → Cmp
def SpecializationUpCoversReduction : Prop := W0 → W1b → W1d → SpecializationUpCovers
def StabilizerNontrivialIffMarkedReduction : Prop := TowerIndicesAndGaloisNoPlace → W0 → CenterlessTorsionFixesPlaceNoPlace → W1b → TypeGOnTowerNoPlace → SpecializationUpCovers → Rdx → StabilizerNontrivialIffMarked
def SpecialTowerOfProperCurveReduction : Prop := TowerGroupProperties → AuxiliaryStatementNine → TowerIndicesAndGaloisNoPlace → W0 → SpecialTowerOfProperCurve
def SepOf : Prop := TowerIsoOfFixedPlaces → FrattiniRigidityAnyCusps → TowerIndicesAndGaloisNoPlace → CenterlessTorsionFixesPlaceNoPlace → W1b → SpecialTowerOfProperCurve → StabilizerNontrivialIffMarked → SpecializationUpCovers → Sep
def PlaceReductionOfHypotheses : Prop := TowerIndicesAndGaloisNoPlace → W0 → W1b → TypeGOnTowerNoPlace → SpecializationUpCovers → Rdx
def OpenSubgroupPlaceReducesReduction : Prop := PlacesBasicProperties → W0 → W1a → W1c → UniqueSubtowerOfMapNoPlace → Rdx → Sep → OpenSubgroupPlaceReduces

end

end MarkedLineValuations
end G
end PadicSections
