import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Decomposition

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def deckToTowerPairKer {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    MarkedLineGaloisGroup l a →* (towerPairProj l a).ker where
  toFun σ := ⟨⟨(1, σ.toRingEquiv), ⟨σ.commutes _, fun _ => σ.commutes _⟩⟩, MonoidHom.mem_ker.mpr rfl⟩
  map_one' := Subtype.ext (Subtype.ext (Prod.ext rfl (RingEquiv.ext fun _ => rfl)))
  map_mul' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext (mul_one 1).symm (RingEquiv.ext fun _ => rfl)))

def CuspsGenerateInertia {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
    [IsTopologicalGroup (TowerAutPairGroup l a)] (c0 : Fin n → (towerPairProj l a).ker) : Prop :=
  ∀ i, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i) V} _ W.1 ∧
    (twStab W).map (deckToTowerPairKer l a) = (Subgroup.zpowers (c0 i)).topologicalClosure

def TowerSectionHypothesesGenusZero {P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop} {p l n : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] {a : Fin n → Option (HE.Cl K)} {s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)} {S₀ PL}
    (hH : SecHyp P p l n ka K a s S₀ PL) [IsTopologicalGroup (TowerAutPairGroup l a)]
    (c0 : Fin n → (towerPairProj l a).ker) (C : CurveFamilyAnyGenus p l n K (towerPairProj l a))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL C (Gla 1 1)) : Prop :=
  TowerSectionHypotheses hH c0 C Gla ze T ∧ C.g = 0 ∧ CuspsGenerateInertia l a c0

def TowerPairGroupProfiniteWithInertia (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  (∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), IsTopologicalGroup (TowerAutPairGroup l a)) ∧
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL
    (hH : SecHyp P p l n ka K a s S₀ PL), SecMuK l K → ∀ [IsTopologicalGroup (TowerAutPairGroup l a)],
    CompactSpace (TowerAutPairGroup l a) ∧ T2Space (TowerAutPairGroup l a) ∧
    TotallyDisconnectedSpace (TowerAutPairGroup l a) ∧ Continuous (towerPairProj l a) ∧
    Function.Surjective (towerPairProj l a) ∧ Continuous (towerPairSectionOfHyp hH) ∧
    ∃ c0 : Fin n → (towerPairProj l a).ker, AllGeneraHypotheses p l n 0 (towerPairProj l a) c0 PL ka S₀ ∧
      InertiaInnerOutside (towerPairProj l a) S₀ ∧ CuspsGenerateInertia l a c0

def SectionPullbackProfiniteWithInertia (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL
    (hH : SecHyp P p l n ka K a s S₀ PL) [IsTopologicalGroup (TowerAutPairGroup l a)]
    (c0 : Fin n → (towerPairProj l a).ker) (C : CurveFamilyAnyGenus p l n K (towerPairProj l a))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL C (Gla 1 1)),
    TowerSectionHypothesesGenusZero hH c0 C Gla ze T →
    (∀ g, g ∈ Gla 1 1) ∧ CompactSpace (SectionPullbackGroup T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    T2Space (SectionPullbackGroup T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    TotallyDisconnectedSpace (SectionPullbackGroup T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    Continuous (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    Function.Surjective (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    InertiaInnerOutside (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)) S₀

def SectionPullbackFrobeniusWithInertia (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL
    (hH : SecHyp P p l n ka K a s S₀ PL) [IsTopologicalGroup (TowerAutPairGroup l a)]
    (c0 : Fin n → (towerPairProj l a).ker) (C : CurveFamilyAnyGenus p l n K (towerPairProj l a))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL C (Gla 1 1)),
    TowerSectionHypothesesGenusZero hH c0 C Gla ze T →
    SecLawFr p l (n + 1) (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl))
      (sectionPullbackCusp T (towerPairSectionOfHyp hH) (fun _ => rfl)) PL

def SectionFiltrationMapWithInertia (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL
    (hH : SecHyp P p l n ka K a s S₀ PL) [IsTopologicalGroup (TowerAutPairGroup l a)]
    (c0 : Fin n → (towerPairProj l a).ker) (C : CurveFamilyAnyGenus p l n K (towerPairProj l a))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL C (Gla 1 1)),
    TowerSectionHypothesesGenusZero hH c0 C Gla ze T →
    ∃ fi : (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)).ker →* MarkedLineGaloisGroup l a,
      SecFil s (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)) (sectionPullbackCusp T (towerPairSectionOfHyp hH) (fun _ => rfl)) fi

theorem sectionTower_of_four_parts_with_inertia (hW : WeilSchmidtFrobenius) (hG : CurveFamilyAllGenera) (hV : virtualCurveTowerWitnessUnique) (hEx : TowerPairGroupProfiniteWithInertia DenseOffPlaces)
    (hEs : SectionPullbackProfiniteWithInertia DenseOffPlaces) (hFr : SectionPullbackFrobeniusWithInertia DenseOffPlaces) (hD : SectionFiltrationMapWithInertia DenseOffPlaces) :
    SecTow DenseOffPlaces SecQCor := by
  intro p l n ka K _ _ _ _ _ a s S₀ PL hH hmu
  have : IsTopologicalGroup (TowerAutPairGroup l a) := hEx.1 K l n a
  obtain ⟨hcp, ht2, htd, hπc, hπs, hsc, c0, hHy, hInn, hcuspsGenInertia⟩ := hEx.2 p l n ka K a s S₀ PL hH hmu
  have hH0 := hH
  obtain ⟨hp, hl, hpl, hn, hK, -, -, -, -, -, -, -, hS₀, -, hP, -⟩ := hH0
  obtain ⟨C, Gla, ze, hg, hF⟩ := hG p l n 0 ka K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL hHy (by omega)
  obtain ⟨T, hOut, hUq⟩ := hV hW p l n ka K hK (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL hp hl hpl
    (by omega) hπc hπs hS₀ hInn hP.1 hP.2 C Gla ze hF
  have hOk : TowerSectionHypothesesGenusZero hH c0 C Gla ze T :=
    ⟨⟨hmu, hcp, ht2, htd, hπc, hπs, hsc, hHy, hInn, hF, hOut, hUq⟩, hg, hcuspsGenInertia⟩
  obtain ⟨-, hcE, ht2E, htdE, hπcE, hπsE, hInnE⟩ := hEs p l n ka K a s S₀ PL hH c0 C Gla ze T hOk
  obtain ⟨fi, hfi⟩ := hD p l n ka K a s S₀ PL hH c0 C Gla ze T hOk
  exact ⟨_, inferInstance, inferInstance, inferInstance, hcE, ht2E, htdE, _, hπcE, hπsE,
    sectionPullbackCusp T (towerPairSectionOfHyp hH) (fun _ => rfl), S₀, hS₀, hInnE, PL, hP,
    hFr p l n ka K a s S₀ PL hH c0 C Gla ze T hOk, fi, hfi⟩

end HR
end G
end PadicSections
