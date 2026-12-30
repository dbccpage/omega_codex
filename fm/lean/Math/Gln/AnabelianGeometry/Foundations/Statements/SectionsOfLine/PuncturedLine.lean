import Gln.AnabelianGeometry.Foundations.Assembly.SectionsOfLine.AlgebraicOverFunctionField
import Gln.AnabelianGeometry.Foundations.Assembly.SectionsOfLine.GraphsOfMaps
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a))
def IsPuncturedLineSection : Prop := (∀ x, IsOpen {g : HE.GK K | s g x = x}) ∧ ∀ g : HE.GK K, FixesLineCoordinate l a (s g) ∧ ∀ c : HE.Cl K, s g (cM l a c) = cM l a (g c)
def IsUnramifiedSectionOutside (S : Set (ValuationSubring K)) : Prop := S.Finite ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g, HE.InertAt g u →
  ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), s g (σ x) = σ (s g x)
def UnitsOffCusps : Set (MarkedLineTower l a) := {y | ∀ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
  ¬ twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) (ptS a) _ W.1 → W.1.valuation y = 1}
def KummerCharacterProportional [Fact l.Prime] (H : Subgroup (HE.GK K)) (y y' : MarkedLineTower l a) (ρ : ℤ_[l]) : Prop := ∀ g ∈ H, (∀ c ∈ HE.kSet (K := K) p, g c = c) →
  ∀ (e : ℕ) (φ ψ : MarkedLineTower l a), φ ^ l ^ e = y → ψ ^ l ^ e = y' → s g φ * ψ ^ ρ.appr e = φ * s g ψ ^ ρ.appr e
def IsMapToTripodOnSubgroup (H : Subgroup (HE.GK K)) (om : H →* RingAut (TT p l K)) (S : Set (ValuationSubring K)) : Prop := IsOpen (H : Set (HE.GK K)) ∧
  (∀ t, IsOpen {g : H | om g t = t}) ∧ (∀ g, om g (algebraMap (RatFunc (kF (K := K) p)) (TT p l K) RatFunc.X) = algebraMap (RatFunc (kF (K := K) p)) (TT p l K) RatFunc.X) ∧
  (∀ (g : H) (c c' : kF (K := K) p), g.1 (c : HE.Cl K) = (c' : HE.Cl K) → om g (algebraMap (RatFunc (kF (K := K) p)) (TT p l K) (RatFunc.C c)) = algebraMap (RatFunc (kF (K := K) p)) (TT p l K) (RatFunc.C c')) ∧
  S.Finite ∧ ∀ w : ValuationSubring (HE.Cl K), HE.below w ∉ S → ∀ g : H, HE.InertAt g.1 w → om g = 1
def IsTripodTowerEmbedding (y : MarkedLineTower l a) (ι : TT p l K →+* MarkedLineTower l a) : Prop := ι (algebraMap (RatFunc (kF (K := K) p)) (TT p l K) RatFunc.X) = y ∧
  ∀ c : kF (K := K) p, ι (algebraMap (RatFunc (kF (K := K) p)) (TT p l K) (RatFunc.C c)) = cM l a (c : HE.Cl K)
end
def GraphDichotomyOnOpenSubgroup : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (H : Subgroup (HE.GK K)) (om : H →* RingAut (TT p l K)) S, IsMapToTripodOnSubgroup p l H om S →
  (∀ g : H, (∀ c ∈ HE.kSet (K := K) p, g.1 c = c) → om g = 1) ∨
  (∃ W : ValuationSubring (TT p l K), (∃ V ∈ Tri (kF (K := K) p), W.comap (algebraMap (RatFunc (kF (K := K) p)) (TT p l K)) = V.1) ∧ ∀ g t, om g t ∈ W ↔ t ∈ W) ∨
  ∃ pi : TT p l K →+* HE.Cl K, ∀ (g : H) (t : TT p l K), pi (om g t) = g.1 (pi t)
def AuxiliaryStatementOne : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)), IsPuncturedLineSection l a s → ∀ S, IsUnramifiedSectionOutside l a s S → ∀ y ∈ UnitsOffCusps l a, 1 - y ∈ UnitsOffCusps l a →
  (∀ c, y ≠ cM l a c) → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → (∀ g ∈ H, s g y = y) →
    ∃ (ι : TT p l K →+* MarkedLineTower l a) (om : H →* RingAut (TT p l K)), IsTripodTowerEmbedding p l a y ι ∧ IsMapToTripodOnSubgroup p l H om S ∧ ∀ (g : H) t, ι (om g t) = s g.1 (ι t)
def Rds {K : Type} [Field K] (p l : ℕ) [Fact l.Prime] {n : ℕ} (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)) {V : Type}
    [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l (kF (K := K) p) (HE.Cl K) (MarkedLineTower l a) V) : Prop := D.U = UnitsOffCusps l a ∧ ∀ y ∈ D.U, ∀ y' ∈ D.U, ∀ (ρ : ℤ_[l])
    (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) → (∀ g ∈ H, s g y = y ∧ s g y' = y') → (D.cl y = (ρ : ℚ_[l]) • D.cl y' ↔ PuncturedLineSections.KummerCharacterProportional p l a s H y y' ρ)
def SectionKeepingSubfield : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)), IsPuncturedLineSection l a s → IsAlgebraicOverFunctionField (kF (K := K) p) (HE.Cl K) ∧
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[l] V) (D : Pos l (kF (K := K) p) (HE.Cl K) (MarkedLineTower l a) V), Rds p l a s D
def PuncturedLineSectionProperty : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)), IsPuncturedLineSection l a s → ∀ S, IsUnramifiedSectionOutside l a s S → ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V]
    (D : Pos l (kF (K := K) p) (HE.Cl K) (MarkedLineTower l a) V), Rds p l a s D → ∀ y ∈ D.U, 1 - y ∈ D.U → Transcendental (HE.Cl K) y →
  D.cl y = 0 ∨ D.cl (1 - y) = 0 ∨ D.cl y = D.cl (1 - y) ∨ ∃ (ρ : ℤ_[l]ˣ) (h : HE.Cl K), D.G y ρ h
def GraphDichotomyOpenSubgroupReduction : Prop := GraphDichotomy → GraphDichotomyOnOpenSubgroup
def PsOf : Prop := Br → KummerCharacterDataExists₂ → Tm → DivisorsDetectExponents → SectionKeepingSubfield
def PuncturedLineSectionOfGraphDichotomy : Prop := AuxiliaryStatementOne → GraphDichotomyOnOpenSubgroup → PuncturedLineSectionProperty

end PuncturedLineSections
end G
end PadicSections
