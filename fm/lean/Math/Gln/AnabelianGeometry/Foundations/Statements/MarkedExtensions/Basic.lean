import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.UnramifiedSection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.FillingQuotients

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂

structure MarkedExtension (K : Type) [Field K] (n : ℕ) where
  E : Type
  [g : Group E] [t : TopologicalSpace E] [tg : IsTopologicalGroup E] [cp : CompactSpace E] [h2 : T2Space E] [td : TotallyDisconnectedSpace E]
  π : E →* HE.GK K
  c : Fin n → π.ker
attribute [instance] MarkedExtension.g MarkedExtension.t MarkedExtension.tg MarkedExtension.cp MarkedExtension.h2 MarkedExtension.td
section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (X : MarkedExtension K n)
def Geo (g : HE.GK K) : Prop := ∀ z ∈ HE.kSet (K := K) p, g z = z
def IsCyclotomicOnKernelCharacters : Prop := ∀ (e : X.E) (j m : ℕ), (∀ ζ : HE.Cl K, ζ ^ l ^ j = 1 → X.π e ζ = ζ ^ m) → ∀ χ : X.π.ker →* Multiplicative (ZMod (l ^ j)),
  IsOpen (χ.ker : Set X.π.ker) → ∀ x : X.π.ker, χ (MulAut.conjNormal e x) = χ x ^ m
def H1 (F : HE.GK K) (Q : ℕ) : Prop := Continuous X.π ∧ Function.Surjective X.π ∧ GenusZeroNumberField.Keeps X.π X.c ∧ IsCyclotomicOnKernelCharacters l X ∧
  (∀ e : X.E, Geo p (X.π e) → ∀ i, ∃ f ∈ X.π.ker, e * (X.c i : X.E) * e⁻¹ = f * (X.c i : X.E) * f⁻¹) ∧
  ∃ (C : MultiplicityOne₂.Cv l) (lab : Fin n → HPlace C.k C.L) (al : _) (ph : _) (e : X.E), X.π e = F ∧ IsGenus C.k C.L 0 ∧
    MultiplicityOne₂.FrobeniusMarkingWitness X.π X.c C (Set.range lab) lab Q al ph e
def GeometricActsInnerOnKernel : Prop := ∀ e : X.E, Geo p (X.π e) → ∃ f ∈ X.π.ker, ∀ x ∈ X.π.ker, e * x * e⁻¹ = f * x * f⁻¹
def IsLineModelWithGoodReduction (u : ValuationSubring (HE.Cl K)) (a : Fin n → Option (HE.Cl K)) (al : MarkedLineGaloisGroup l a ≃ₜ* X.π.ker) : Prop := PtNorm a ∧
  (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧ (∀ x y : HE.Cl K, some x ∈ Set.range a → some y ∈ Set.range a → x ≠ y → u.valuation (x - y) = 1) ∧
  Mark X.π.ker X.c l a al ∧ ∀ (g : HE.GK K) (gh : MarkedLineTower l a ≃+* MarkedLineTower l a), FixesLineCoordinate l a gh → (∀ x : HE.Cl K, gh (cM l a x) = cM l a (g x)) →
    ∃ e : X.E, X.π e = g ∧ Rel X.π.ker l a gh al e
def Fil {m : ℕ} (X' : MarkedExtension K m) (σ : Fin m → Fin n) (i₀ : Fin n) (q : X.E →* X'.E) (s : HE.GK K →* X'.E) : Prop := Continuous q ∧
  Function.Surjective q ∧ X'.π.comp q = X.π ∧ (∀ i, (X'.c i : X'.E) = q (X.c (σ i))) ∧
  q.ker = (Subgroup.normalClosure {x | ∃ i ∉ Set.range σ, x = (X.c i : X.E)}).topologicalClosure ∧ Continuous s ∧
  ∀ e : X.E, (∀ x, x ∈ GenusZeroNumberField.KernelMarkedClosure X.π.ker X.c i₀ ↔ MulAut.conjNormal e x ∈ GenusZeroNumberField.KernelMarkedClosure X.π.ker X.c i₀) → s (X.π e) = q e
def IsTowerActionOfSection {a : Fin n → Option (HE.Cl K)} (al : MarkedLineGaloisGroup l a ≃ₜ* X.π.ker) (s : HE.GK K →* X.E) (r : HE.GK K →* RingAut (MarkedLineTower l a)) : Prop :=
  IsPuncturedLineSection l a r ∧ ∀ g, X.π (s g) = g ∧ Rel X.π.ker l a (r g) al (s g)
def AgreeOnSecondGradedPiece (X' : MarkedExtension K n) (ga : X.π.ker ≃ₜ* X'.π.ker) : Prop := ∀ e : X.E, Geo p (X.π e) → ∃ e' : X'.E, X'.π e' = X.π e ∧ ∀ x : X.π.ker,
  ((ga (MulAut.conjNormal e x) * (MulAut.conjNormal e' (ga x))⁻¹ : X'.π.ker) : X'.E) ∈ (lowerCentralSeries X'.π.ker 2).topologicalClosure
end
def ForallPlaceSetting (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : ValuationSubring (HE.Cl K)) (_ : HE.GK K) (_ : ℕ), Prop) : Prop :=
  ∀ (p l d : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], IsFunField ka K →
    ∀ (u : ValuationSubring (HE.Cl K)) (F : HE.GK K), u ≠ ⊤ → HE.Fr p F u d → P p l K u F (p ^ d)
def ExtensionInnerOrCurveOffFinite : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n) (S : Set (ValuationSubring K)), S.Finite → InertiaInnerOutside X.π S → H1 p l X F Q →
  GeometricActsInnerOnKernel p X ∨ ∃ a al, IsLineModelWithGoodReduction l X u a al
def HFl : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n m : ℕ) (X : MarkedExtension K n) (S : Set (ValuationSubring K)) (σ : Fin m → Fin n) (i₀ : Fin n), InertiaInnerOutside X.π S → H1 p l X F Q → 3 ≤ m →
  Function.Injective σ → i₀ ∉ Set.range σ → ∃ (X' : MarkedExtension K m) (q : _) (s : _), Fil X X' σ i₀ q s ∧ InertiaInnerOutside X'.π S ∧ H1 p l X' F Q ∧ Kal.IsUnramifiedSection S X'.π s
def HKq : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n m : ℕ) (X : MarkedExtension K n) (X' : MarkedExtension K m) σ i₀ q s a al, 3 ≤ m → H1 p l X F Q → Function.Injective σ → i₀ ∉ Set.range σ →
  Fil X X' σ i₀ q s → IsLineModelWithGoodReduction l X' u a al → ∃ r x, IsTowerActionOfSection l X' al s r ∧ KeepsFibrePlaceOffCusps l a u (r F) x
def MarkedExtensionRigidity : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X X' : MarkedExtension K n) ga, H1 p l X F Q → H1 p l X' F Q → MultiplicityOne₂.PreservesCuspGroups X.π X'.π X.c X'.c ga →
  MatchesOuterAction X.π X'.π ga F → AgreeOnSecondGradedPiece p X X' ga → ∀ g, MatchesOuterAction X.π X'.π ga g
def HBs : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ X : MarkedExtension K 3, H1 p l X F Q → GeometricActsInnerOnKernel p X ∧ ∃ a al, IsLineModelWithGoodReduction l X u a al
def TripodConstantOrPoint : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (X : MarkedExtension K 3) (S : Set (ValuationSubring K)) s a al r x, H1 p l X F Q → IsLineModelWithGoodReduction l X u a al → IsTowerActionOfSection l X al s r → IsUnramifiedSectionOutside l a r S → KeepsFibrePlaceOffCusps l a u (r F) x →
  (∀ g, Geo p g → ∀ y ∈ X.π.ker, s g * y = y * s g) ∨ ∃ al' r' μ, IsLineModelWithGoodReduction l X u a al' ∧ IsTowerActionOfSection l X al' s r' ∧ μ ∉ HE.kSet (K := K) p ∧ FixesPlaceOverPoint l a r' μ ∧ KeepsFibrePlaceOffCusps l a u (r' F) μ
def HTr : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X' : MarkedExtension K n) s a al r μ, 3 ≤ n → H1 p l X' F Q → IsLineModelWithGoodReduction l X' u a al → IsTowerActionOfSection l X' al s r → FixesPlaceOverPoint l a r μ → KeepsFibrePlaceOffCusps l a u (r F) μ →
  ∃ (Z : MarkedExtension K (n + 1)) (c' : Fin n → X'.π.ker) (q : _) (al' : _), H1 p l Z F Q ∧ IsLineModelWithGoodReduction l Z u (Fin.snoc a (some μ)) al' ∧
    MultiplicityOne₂.PreservesCuspGroups X'.π X'.π X'.c c' (ContinuousMulEquiv.refl _) ∧ Fil Z { X' with c := c' } Fin.castSucc (Fin.last n) q s
def HMq : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X Z : MarkedExtension K (n + 1)) (X' : MarkedExtension K n) (c' : Fin n → X'.π.ker) q q' s, 3 ≤ n → H1 p l X F Q → H1 p l Z F Q →
  MultiplicityOne₂.PreservesCuspGroups X'.π X'.π X'.c c' (ContinuousMulEquiv.refl _) → Fil X X' Fin.castSucc (Fin.last n) q s → Fil Z { X' with c := c' } Fin.castSucc (Fin.last n) q' s →
    ∃ ga, MultiplicityOne₂.PreservesCuspGroups X.π Z.π X.c Z.c ga ∧ MatchesOuterAction X.π Z.π ga F ∧ AgreeOnSecondGradedPiece p X Z ga
def FirstTripodSectionsConstant : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n) (S : Set (ValuationSubring K)) (σ : Fin 3 → Fin n), S.Finite → InertiaInnerOutside X.π S → H1 p l X F Q → Function.Injective σ →
  (∀ (X' : MarkedExtension K 3) i₀ q s, i₀ ∉ Set.range σ → Fil X X' σ i₀ q s → ∀ g, Geo p g → ∀ y ∈ X'.π.ker, s g * y = y * s g) → GeometricActsInnerOnKernel p X
def HTu : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (W : Fin n → towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
  3 ≤ n → PtNorm a → Fxa a → PointsDistinctAtPlace a u → (∀ i, twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i) V} _ (W i).1) →
  ∃ (Z : MarkedExtension K n) (al : MarkedLineGaloisGroup l a ≃ₜ* Z.π.ker) (act : Z.E →* RingAut (MarkedLineTower l a)), H1 p l Z F Q ∧ IsLineModelWithGoodReduction l Z u a al ∧ Function.Injective act ∧ (∀ e : Z.E, LiesOverConstantAutomorphism l a (act e) (Z.π e)) ∧
    (∀ (g : HE.GK K) (θ : RingAut (MarkedLineTower l a)), LiesOverConstantAutomorphism l a θ g → θ ∈ act.range) ∧ (∀ (σ : MarkedLineGaloisGroup l a) (y : MarkedLineTower l a), act (al σ : Z.E) y = σ y) ∧
    (∀ y : MarkedLineTower l a, IsOpen {e : Z.E | act e y = y}) ∧ (∀ i, (twStab (W i)).map al.toMulEquiv.toMonoidHom = GenusZeroNumberField.KernelMarkedClosure Z.π.ker Z.c i) ∧
    ∀ e : Z.E, Z.π e = F → ∃ (C : MultiplicityOne₂.Cv l) (lab : Fin n → HPlace C.k C.L) (al₀ : _) (ph : _), MultiplicityOne₂.FrobeniusMarkingWitness Z.π Z.c C (Set.range lab) lab Q al₀ ph e ∧
      ∀ (W₀ : towerPlace C.k C.L C.A l (Set.range lab)) (y : HPlace C.k C.L), y ∉ Set.range lab → CurveTraceFormula.lies W₀ y → CurveTraceFormula.keeps ph 1 W₀ → ∃ x, KeepsFibrePlaceOffCusps l a u (act e) x
def MarkedExtensionOfTowerGoodReduction : Prop := AuxiliaryStatementNine → HTu
def HTrOf : Prop := HTu → HTr
def MarkedExtensionOfInnerFormTower : Prop := CurveSolutionUniqueness.InnerFormTowerIsomorphism → FrattiniRigidityAnyCusps → HTu → HKq
def MarkedExtensionFirstReduction : Prop := TripodProfiniteGroupLemma → AffineCurveCorrespondences.KummerCharacterDataExists₂ → Tm → WeightTwoUnramifiedVanishing → MarkedExtensionRigidity
def MarkedExtensionOfTowerMapMatch : Prop := TowerMapIsMatch → HTu → MarkedExtensionRigidity → HBs
def HG4Of : Prop := AuxiliaryStatementOne → GraphDichotomyOnOpenSubgroup → TripodFrobeniusFixesTwoPlaces → AuxiliaryStatementNine → AuxiliaryStatement₃ → TripodConstantOrPoint
def MarkedExtensionOfTowerIso : Prop := TowerIsoOfFixedPlaces → FrattiniRigidityAnyCusps → HMq
def MarkedExtensionSecondReduction : Prop := TripodProfiniteGroupLemma → AffineCurveCorrespondences.KummerCharacterDataExists₂ → Tm → WeightTwoUnramifiedVanishing → HFl → HKq → HBs → TripodConstantOrPoint → FirstTripodSectionsConstant
def ExtensionInnerOrCurveReduction : Prop := HFl → HKq → MarkedExtensionRigidity → HBs → TripodConstantOrPoint → HTr → HMq → FirstTripodSectionsConstant → PointAtOnePlaceIsPoint → ExtensionInnerOrCurveOffFinite

end PuncturedLineSections
end G
end PadicSections
