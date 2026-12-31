import Gln.AnabelianGeometry.Foundations.Assembly.SectionsOfLine.PuncturedLine
import Gln.AnabelianGeometry.Foundations.Statements.Sections.PointedIsomorphism

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

abbrev LineTowerField (k : Type) [Field k] (l : ℕ) (S : Set (HPlace k (RatFunc k))) : Type := twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S
def C0 (l : ℕ) {k : Type} [Field k] (c : k ≃+* k) : Prop := ∀ (e : ℕ) (η : k), η ^ l ^ e = 1 → c η = η
section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
def FiniteMarkedPoints : Set (HE.Cl K) := {x | some x ∈ Set.range a}
def Fxa : Prop := ∀ (g : HE.GK K) (i : Fin n), Option.map (⇑g) (a i) = a i
def IsNonisotrivial : Prop := ∃ g ∈ FiniteMarkedPoints a, g ∉ HE.kSet (K := K) p
def LiesOverConstantAutomorphism (θ : RingAut (MarkedLineTower l a)) (g : HE.GK K) : Prop := FixesLineCoordinate l a θ ∧ ∀ x : HE.Cl K, θ (cM l a x) = cM l a (g x)
def PointsDistinctAtPlace (u : ValuationSubring (HE.Cl K)) : Prop := u ≠ ⊤ ∧ ∀ x ∈ FiniteMarkedPoints a, ∀ y ∈ FiniteMarkedPoints a, x ≠ y → u.valuation (x - y) = 1
def LiesOverGaussRing (u : ValuationSubring (HE.Cl K)) (w : ValuationSubring (MarkedLineTower l a)) : Prop :=
  (∀ x : HE.Cl K, cM l a x ∈ w ↔ x ∈ u) ∧ ∀ x ∈ u, w.valuation (tM l a - cM l a x) = 1
def KeepsFibrePlaceOffCusps (u : ValuationSubring (HE.Cl K)) (θ : RingAut (MarkedLineTower l a)) (x : HE.Cl K) : Prop := PointsDistinctAtPlace a u ∧ (∀ y ∈ FiniteMarkedPoints a, u.valuation (x - y) = 1) ∧
  ∃ P w : ValuationSubring (MarkedLineTower l a), LiesOverGaussRing l a u w ∧ P ≤ w ∧ P.valuation (tM l a - cM l a x) < 1 ∧ ∀ y : MarkedLineTower l a, θ y ∈ P ↔ y ∈ P
def FixesPlaceOverPoint (s : HE.GK K →* RingAut (MarkedLineTower l a)) (μ : HE.Cl K) : Prop := μ ∉ FiniteMarkedPoints a ∧ ∃ P : ValuationSubring (MarkedLineTower l a), (∀ x : HE.Cl K, cM l a x ∈ P) ∧
  P.valuation (tM l a - cM l a μ) < 1 ∧ ∀ (g : HE.GK K) (y : MarkedLineTower l a), s g y ∈ P ↔ y ∈ P
end
def PointAtOnePlaceIsPoint : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → IsNonisotrivial p a → ∀ (s : HE.GK K →* RingAut (MarkedLineTower l a)) (S : Set (ValuationSubring K)), IsPuncturedLineSection l a s → IsUnramifiedSectionOutside l a s S →
  ∀ (u : ValuationSubring (HE.Cl K)) (F : HE.GK K) (d : ℕ) (x : HE.Cl K), HE.Fr p F u d → KeepsFibrePlaceOffCusps l a u (s F) x → ∃ μ : HE.Cl K, FixesPlaceOverPoint l a s μ ∧ KeepsFibrePlaceOffCusps l a u (s F) μ
def TripodEmbedsInTower : Prop := ∀ (l : ℕ) [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] (j : k →+* Ω) (S : Set (HPlace Ω (RatFunc Ω))) (y : LineTowerField Ω l S)
    (cc : Ω →+* LineTowerField Ω l S), cc = (algebraMap (RatFunc Ω) (LineTowerField Ω l S)).comp RatFunc.C → (l : Ω) ≠ 0 → y ∉ cc.range →
  (∀ W : towerPlace Ω (RatFunc Ω) (AlgebraicClosure (RatFunc Ω)) l S, ¬ twOverSet Ω (RatFunc Ω) S _ W.1 → W.1.valuation y = 1 ∧ W.1.valuation (1 - y) = 1) →
  ∃ ι : LineTowerField k l (Tri k) →+* LineTowerField Ω l S, ι (algebraMap (RatFunc k) _ RatFunc.X) = y ∧ (∀ c : k, ι (algebraMap (RatFunc k) _ (RatFunc.C c)) = cc (j c)) ∧
    ∀ (θ : RingAut (LineTowerField Ω l S)) (σ : k ≃+* k), θ y = y → (∀ c : k, θ (cc (j c)) = cc (j (σ c))) → ∀ t : LineTowerField k l (Tri k), θ (ι t) ∈ ι.range
def TripodFrobeniusFixesTwoPlaces : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p ≠ l → PadicSections.V.IsAlgebraicOverFiniteField k → ∀ (ph : RingAut (LineTowerField k l (Tri k))) (m : ℕ) (W W' : ValuationSubring (LineTowerField k l (Tri k))) (x : k), 1 ≤ m →
  ph (algebraMap (RatFunc k) _ RatFunc.X) = algebraMap (RatFunc k) _ RatFunc.X →
  (∀ c : k, ph (algebraMap (RatFunc k) _ (RatFunc.C c)) = algebraMap (RatFunc k) _ (RatFunc.C (c ^ p ^ m))) → (∀ t, ph t ∈ W ↔ t ∈ W) → (∀ t, ph t ∈ W' ↔ t ∈ W') →
  x ≠ 0 → x ≠ 1 → W.valuation (algebraMap (RatFunc k) _ (RatFunc.X - RatFunc.C x)) < 1 → W' ≠ ⊤ →
    ∃ c : k ≃+* k, C0 l c ∧ W'.valuation (algebraMap (RatFunc k) _ (RatFunc.X - RatFunc.C (c x))) < 1
def CommonElementPointAndCusps : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p ≠ l → PadicSections.V.IsAlgebraicOverFiniteField k → ∀ (ι : Type) [Finite ι] [Nonempty ι] (x x' : k) (b : ι → k) (B : ℕ),
  (∀ e : ℕ, ∃ (ξ ξ' : k) (w : ι → k), ξ ^ l ^ e = x ∧ ξ' ^ l ^ e = x' ∧ ∀ i, w i ^ l ^ e = b i ∧ ∃ Z : Finset (k × k), Z.card ≤ B * l ^ e ∧ ∀ η ζ : k,
    η ^ l ^ e = 1 → ζ ^ l ^ e = 1 → (η, ζ) ∉ Z → ζ * w i ≠ η ∧ ∃ c : k ≃+* k, C0 l c ∧ c ((ξ - η) / (ζ * w i - η)) = (ξ' - η) / (ζ * w i - η)) →
  ∃ c : k ≃+* k, C0 l c ∧ c x = x' ∧ ∀ i, c (b i) = b i
def ExistsCommutingLift : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p ≠ l → PadicSections.V.IsAlgebraicOverFiniteField k → ∀ (n : ℕ) (a : Fin n → Option k) (c : k ≃+* k), 3 ≤ n → PtNorm a → C0 l c → (∀ i, Option.map (⇑c) (a i) = a i) →
  ∃ θ : RingAut (MarkedLineTower l a), FixesLineCoordinate l a θ ∧ (∀ x : k, θ (cM l a x) = cM l a (c x)) ∧ ∀ (σ : MarkedLineGaloisGroup l a) (y : MarkedLineTower l a), θ (σ y) = σ (θ y)
def AuxiliaryStatementSix : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)) (S : Set (ValuationSubring K)) (V : Type) [AddCommGroup V]
    [Module ℚ_[l] V] (D : Pos l (kF (K := K) p) (HE.Cl K) (MarkedLineTower l a) V), IsPuncturedLineSection l a s → IsUnramifiedSectionOutside l a s S → Rds p l a s D →
  ∀ y ∈ D.U, 1 - y ∈ D.U → Transcendental (HE.Cl K) y → ∀ (F : HE.GK K) (d : ℕ) (P : ValuationSubring (MarkedLineTower l a)) (y₀ : kF (K := K) p),
    (∀ x : MarkedLineTower l a, s F x ∈ P ↔ x ∈ P) → y₀ ≠ 0 → y₀ ≠ 1 → P.valuation (y - cM l a (y₀ : HE.Cl K)) < 1 → 1 ≤ d → HasFrobeniusDegree₃ p F d →
    (D.cl y = 0 ∧ D.cl (1 - y) = 0) ∨ ∃ (ρ : ℤ_[l]ˣ) (h : HE.Cl K), D.G y ρ h
def AuxiliaryStatementSeven : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)) (S : Set (ValuationSubring K)) (V : Type) [AddCommGroup V]
    [Module ℚ_[l] V] (D : Pos l (kF (K := K) p) (HE.Cl K) (MarkedLineTower l a) V), IsPuncturedLineSection l a s → IsUnramifiedSectionOutside l a s S → Rds p l a s D →
  ∀ y ∈ D.U, 1 - y ∈ D.U → Transcendental (HE.Cl K) y → ∀ (F : HE.GK K) (d : ℕ) (P : ValuationSubring (MarkedLineTower l a)) (y₀ : kF (K := K) p),
    (∀ x : MarkedLineTower l a, s F x ∈ P ↔ x ∈ P) → y₀ ≠ 0 → y₀ ≠ 1 → P.valuation (y - cM l a (y₀ : HE.Cl K)) < 1 → ∀ (u : ValuationSubring (HE.Cl K)) (h : HE.Cl K), u ≠ ⊤ → HE.Fr p F u d →
    h ∉ HE.kSet (K := K) p → D.cl y = D.br h → D.cl (1 - y) = D.br (1 - h) → ∃ c : kF (K := K) p ≃+* kF (K := K) p, C0 l c ∧ u.valuation (h - (c y₀ : HE.Cl K)) < 1
def AuxiliaryStatementEight : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)) (S : Set (ValuationSubring K)) (V : Type) [AddCommGroup V]
    [Module ℚ_[l] V] (D : Pos l (kF (K := K) p) (HE.Cl K) (MarkedLineTower l a) V), IsPuncturedLineSection l a s → IsUnramifiedSectionOutside l a s S → Rds p l a s D →
  3 ≤ n → PtNorm a → IsNonisotrivial p a → ∀ (u : ValuationSubring (HE.Cl K)) (F : HE.GK K) (d : ℕ) (x : HE.Cl K) (x₀ : kF (K := K) p), HE.Fr p F u d → KeepsFibrePlaceOffCusps l a u (s F) x →
    u.valuation (x - (x₀ : HE.Cl K)) < 1 → D.HasNoCuspidalTripod (tM l a) (FiniteMarkedPoints a) ∧ ∀ μ : HE.Cl K, D.HasClassesAtPoints (tM l a) (FiniteMarkedPoints a) μ → ∃ c : kF (K := K) p ≃+* kF (K := K) p, C0 l c ∧ u.valuation (μ - (c x₀ : HE.Cl K)) < 1 ∧
      ∀ y ∈ FiniteMarkedPoints a, ∀ y₀ : kF (K := K) p, u.valuation (y - (y₀ : HE.Cl K)) < 1 → c y₀ = y₀
def AuxiliaryStatementNine : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → ∀ u : ValuationSubring (HE.Cl K), PointsDistinctAtPlace a u → ∃ (a' : Fin n → Option (kF (K := K) p)) (w : ValuationSubring (MarkedLineTower l a)) (res : w →+* MarkedLineTower l a')
    (b : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l a'), PtNorm a' ∧ (∀ (i : Fin n) (x : HE.Cl K), a i = some x → ∃ x₀ : kF (K := K) p, a' i = some x₀ ∧ u.valuation (x - (x₀ : HE.Cl K)) < 1) ∧
  (∀ w' : ValuationSubring (MarkedLineTower l a), LiesOverGaussRing l a u w' ↔ w' = w) ∧ Function.Surjective res ∧ (∀ x : w, res x = 0 ↔ w.valuation (x : MarkedLineTower l a) < 1) ∧
  (∀ x : w, ((x : MarkedLineTower l a) = tM l a → res x = tM l a') ∧ ∀ c : kF (K := K) p, (x : MarkedLineTower l a) = cM l a (c : HE.Cl K) → res x = cM l a' c) ∧
  (∀ (σ : MarkedLineGaloisGroup l a) (x y : w), (y : MarkedLineTower l a) = σ x → res y = b σ (res x)) ∧ ∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
    twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i) V} _ W.1 → ∃ W' : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p)) (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS a'),
      twOverSet (kF (K := K) p) (RatFunc (kF (K := K) p)) {V | OverPt (a' i) V} _ W'.1 ∧ (twStab W).map b.toMulEquiv.toMonoidHom = twStab W'
def EqualClassesPlaceFirstProperty : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → ∀ (u : ValuationSubring (HE.Cl K)) (F : HE.GK K) (θ : RingAut (MarkedLineTower l a)) (x μ : HE.Cl K) (x₀ : kF (K := K) p) (c : kF (K := K) p ≃+* kF (K := K) p), LiesOverConstantAutomorphism l a θ F →
  KeepsFibrePlaceOffCusps l a u θ x → u.valuation (x - (x₀ : HE.Cl K)) < 1 → C0 l c → u.valuation (μ - (c x₀ : HE.Cl K)) < 1 →
  (∀ y ∈ FiniteMarkedPoints a, ∀ y₀ : kF (K := K) p, u.valuation (y - (y₀ : HE.Cl K)) < 1 → c y₀ = y₀) → KeepsFibrePlaceOffCusps l a u θ μ
def EqualClassesPlaceSecondProperty : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → ∀ (u : ValuationSubring (HE.Cl K)) (F : HE.GK K) (θ θ' : RingAut (MarkedLineTower l a)) (x : HE.Cl K), LiesOverConstantAutomorphism l a θ F → LiesOverConstantAutomorphism l a θ' F →
  KeepsFibrePlaceOffCusps l a u θ x → KeepsFibrePlaceOffCusps l a u θ' x → ∃ σ : MarkedLineGaloisGroup l a, ∀ y : MarkedLineTower l a, θ' (σ y) = σ (θ y)
def AuxiliaryStatement₃ : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ μ : HE.Cl K, μ ∉ FiniteMarkedPoints a → (∀ g : HE.GK K, g μ = μ) → ∃ s : HE.GK K →* RingAut (MarkedLineTower l a), IsPuncturedLineSection l a s ∧ FixesPlaceOverPoint l a s μ ∧
  ∀ (u : ValuationSubring (HE.Cl K)) (F : HE.GK K), PointsDistinctAtPlace a u → (∀ y ∈ FiniteMarkedPoints a, u.valuation (μ - y) = 1) → (∀ x : HE.Cl K, F x ∈ u ↔ x ∈ u) → KeepsFibrePlaceOffCusps l a u (s F) μ
def EqualClassesCommonElement : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ (s s' : HE.GK K →* RingAut (MarkedLineTower l a)) (F : HE.GK K) (d : ℕ), IsPuncturedLineSection l a s → IsPuncturedLineSection l a s' → 1 ≤ d → HasFrobeniusDegree₃ p F d → s F = s' F →
  (∀ g : HE.GK K, HasFrobeniusDegree₃ p g 0 → ∀ x ∈ FiniteMarkedPoints a, ∀ (e : ℕ) (φ : MarkedLineTower l a), φ ^ l ^ e = tM l a - cM l a x → s g φ = s' g φ) → s = s'
def TwoFixedPlacesOfTripodEmbedding : Prop := TowerIsoOfFixedPlaces → TripodEmbedsInTower → TripodFrobeniusFixesTwoPlaces
def TripodQuotientOfTripodEmbedding : Prop := TripodEmbedsInTower → AuxiliaryStatementOne
def EqualClassesFirstReduction : Prop := AuxiliaryStatementOne → GraphDichotomyOnOpenSubgroup → TripodFrobeniusFixesTwoPlaces → AuxiliaryStatementSix
def EqualClassesSecondReduction : Prop := AuxiliaryStatementOne → GraphDichotomyOnOpenSubgroup → SectionKeepingSubfield → AlgebraicSectionUniqueness → TripodFrobeniusFixesTwoPlaces → AuxiliaryStatementSeven
def McOf : Prop := SectionKeepingSubfield → PuncturedLineSectionProperty → AuxiliaryStatementFive → AuxiliaryStatementSix → AuxiliaryStatementSeven → CommonElementPointAndCusps → AuxiliaryStatementEight
def MvOf : Prop := AuxiliaryStatementNine → ExistsCommutingLift → EqualClassesPlaceFirstProperty
def EqualClassesOfTowerGoodReduction : Prop := AuxiliaryStatementNine → EqualClassesPlaceSecondProperty
def SpecialisationOfTowerGoodReduction : Prop := AuxiliaryStatementNine → AuxiliaryStatement₃
def EqualClassesCommonElementReduction : Prop := TripodTopologicalGroupLemma → TripodProfiniteGroupLemma → KummerCharacterDataExists₂ → Tm → WeightTwoUnramifiedVanishing → AuxiliaryStatementNine → EqualClassesCommonElement
def EqualClassesReduction : Prop := SectionKeepingSubfield → PuncturedLineSectionProperty → AuxiliaryStatementFive → AuxiliaryStatementEight → EqualClassesPlaceFirstProperty → EqualClassesPlaceSecondProperty → AuxiliaryStatement₃ → EqualClassesCommonElement → PointAtOnePlaceIsPoint

end PuncturedLineSections
end G
end PadicSections
