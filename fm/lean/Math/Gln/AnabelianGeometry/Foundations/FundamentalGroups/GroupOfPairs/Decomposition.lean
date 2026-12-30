import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Defs

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section Es

variable {K : Type} [Field K] {p l n : ℕ} {a : Fin n → Option (HE.Cl K)}
  [IsTopologicalGroup (TowerAutPairGroup l a)] {c0 : Fin n → (towerPairProj l a).ker}
  {S : Set (ValuationSubring K)} {PL : Set (ValuationSubring (HE.Cl K))}
  {C : CurveFamilyAnyGenus p l n K (towerPairProj l a)} {Gp : Subgroup (HE.GK K)}
  (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S PL C Gp)
  (sec : HE.GK K →* TowerAutPairGroup l a) (hsec : ∀ g, towerPairProj l a (sec g) = g)

def sectionToFirstLevel : Gp →* T.E 1 :=
  T.qq.comp (MonoidHom.codRestrict (sec.comp Gp.subtype) (Subgroup.comap (towerPairProj l a) Gp)
    (fun g => by
      show towerPairProj l a (sec g) ∈ Gp
      rw [hsec]
      exact g.2))

def sectionPullbackSubgroup : Subgroup (Gp × T.E 2) :=
  MonoidHom.eqLocus ((sectionToFirstLevel T sec hsec).comp (MonoidHom.fst _ _)) ((T.pr 1).comp (MonoidHom.snd _ _))

abbrev SectionPullbackGroup : Type := ↥(sectionPullbackSubgroup T sec hsec)

def sectionPullbackProj : SectionPullbackGroup T sec hsec →* HE.GK K :=
  Gp.subtype.comp ((MonoidHom.fst _ _).comp (sectionPullbackSubgroup T sec hsec).subtype)

def sectionPullbackCusp (i : Fin (n + 1)) : (sectionPullbackProj T sec hsec).ker :=
  ⟨⟨(1, (T.c 1 i : T.E 2)), by
      show sectionToFirstLevel T sec hsec 1 = T.pr 1 (T.c 1 i : T.E 2)
      rw [map_one]
      exact (MonoidHom.mem_ker.mp (T.c 1 i).2).symm⟩, MonoidHom.mem_ker.mpr rfl⟩

end Es

def towerPairSectionOfHyp {P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop} {p l n : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] {a : Fin n → Option (HE.Cl K)} {s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)} {S₀ PL}
    (hH : SecHyp P p l n ka K a s S₀ PL) : HE.GK K →* TowerAutPairGroup l a :=
  towerPairSection s hH.2.2.2.2.2.2.2.2.1 hH.2.2.2.2.2.2.2.2.2.1 hH.2.2.2.2.2.2.2.2.2.2.1

def TowerSectionHypotheses {P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop} {p l n : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] {a : Fin n → Option (HE.Cl K)} {s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)} {S₀ PL}
    (hH : SecHyp P p l n ka K a s S₀ PL) [IsTopologicalGroup (TowerAutPairGroup l a)]
    (c0 : Fin n → (towerPairProj l a).ker) (C : CurveFamilyAnyGenus p l n K (towerPairProj l a))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL C (Gla 1 1)) : Prop :=
  SecMuK l K ∧ CompactSpace (TowerAutPairGroup l a) ∧ T2Space (TowerAutPairGroup l a) ∧
  TotallyDisconnectedSpace (TowerAutPairGroup l a) ∧ Continuous (towerPairProj l a) ∧
  Function.Surjective (towerPairProj l a) ∧ Continuous (towerPairSectionOfHyp hH) ∧
  AllGeneraHypotheses p l n 0 (towerPairProj l a) c0 PL ka S₀ ∧ InertiaInnerOutside (towerPairProj l a) S₀ ∧
  IsCurveFamily p l n (towerPairProj l a) c0 PL C Gla ze ∧ VcTowOutG T ∧ VcTowUniq T

def TowerPairGroupProfinite (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  (∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), IsTopologicalGroup (TowerAutPairGroup l a)) ∧
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL
    (hH : SecHyp P p l n ka K a s S₀ PL), SecMuK l K → ∀ [IsTopologicalGroup (TowerAutPairGroup l a)],
    CompactSpace (TowerAutPairGroup l a) ∧ T2Space (TowerAutPairGroup l a) ∧
    TotallyDisconnectedSpace (TowerAutPairGroup l a) ∧ Continuous (towerPairProj l a) ∧
    Function.Surjective (towerPairProj l a) ∧ Continuous (towerPairSectionOfHyp hH) ∧
    ∃ c0 : Fin n → (towerPairProj l a).ker, AllGeneraHypotheses p l n 0 (towerPairProj l a) c0 PL ka S₀ ∧
      InertiaInnerOutside (towerPairProj l a) S₀

def SectionPullbackProfinite (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL
    (hH : SecHyp P p l n ka K a s S₀ PL) [IsTopologicalGroup (TowerAutPairGroup l a)]
    (c0 : Fin n → (towerPairProj l a).ker) (C : CurveFamilyAnyGenus p l n K (towerPairProj l a))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL C (Gla 1 1)),
    TowerSectionHypotheses hH c0 C Gla ze T →
    (∀ g, g ∈ Gla 1 1) ∧ CompactSpace (SectionPullbackGroup T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    T2Space (SectionPullbackGroup T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    TotallyDisconnectedSpace (SectionPullbackGroup T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    Continuous (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    Function.Surjective (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)) ∧
    InertiaInnerOutside (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)) S₀

def SectionPullbackFrobeniusData (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL
    (hH : SecHyp P p l n ka K a s S₀ PL) [IsTopologicalGroup (TowerAutPairGroup l a)]
    (c0 : Fin n → (towerPairProj l a).ker) (C : CurveFamilyAnyGenus p l n K (towerPairProj l a))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL C (Gla 1 1)),
    TowerSectionHypotheses hH c0 C Gla ze T →
    SecLawFr p l (n + 1) (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl))
      (sectionPullbackCusp T (towerPairSectionOfHyp hH) (fun _ => rfl)) PL

def SectionFiltrationMap (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL
    (hH : SecHyp P p l n ka K a s S₀ PL) [IsTopologicalGroup (TowerAutPairGroup l a)]
    (c0 : Fin n → (towerPairProj l a).ker) (C : CurveFamilyAnyGenus p l n K (towerPairProj l a))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (T : VcTowG p l n K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL C (Gla 1 1)),
    TowerSectionHypotheses hH c0 C Gla ze T →
    ∃ fi : (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)).ker →* MarkedLineGaloisGroup l a,
      SecFil s (sectionPullbackProj T (towerPairSectionOfHyp hH) (fun _ => rfl)) (sectionPullbackCusp T (towerPairSectionOfHyp hH) (fun _ => rfl)) fi

abbrev DenseOffPlaces : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
    Set (ValuationSubring (HE.Cl K)) → Prop :=
  fun p _ _ S₀ PL => (∀ u ∈ PL, HE.below u ∉ S₀) ∧ IsDensePlaceSet p PL

theorem sectionTower_of_four_parts (hW : WeilSchmidtFrobenius) (hG : CurveFamilyAllGenera) (hV : virtualCurveTowerWitnessUnique) (hEx : TowerPairGroupProfinite DenseOffPlaces)
    (hEs : SectionPullbackProfinite DenseOffPlaces) (hFr : SectionPullbackFrobeniusData DenseOffPlaces) (hD : SectionFiltrationMap DenseOffPlaces) :
    SecTow DenseOffPlaces SecQCor := by
  intro p l n ka K _ _ _ _ _ a s S₀ PL hH hmu
  have : IsTopologicalGroup (TowerAutPairGroup l a) := hEx.1 K l n a
  obtain ⟨hcp, ht2, htd, hπc, hπs, hsc, c0, hHy, hInn⟩ := hEx.2 p l n ka K a s S₀ PL hH hmu
  have hH0 := hH
  obtain ⟨hp, hl, hpl, hn, hK, -, -, -, -, -, -, -, hS₀, -, hP, -⟩ := hH0
  obtain ⟨C, Gla, ze, hg, hF⟩ := hG p l n 0 ka K (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL hHy (by omega)
  obtain ⟨T, hOut, hUq⟩ := hV hW p l n ka K hK (TowerAutPairGroup l a) (towerPairProj l a) c0 S₀ PL hp hl hpl
    (by omega) hπc hπs hS₀ hInn hP.1 hP.2 C Gla ze hF
  have hOk : TowerSectionHypotheses hH c0 C Gla ze T :=
    ⟨hmu, hcp, ht2, htd, hπc, hπs, hsc, hHy, hInn, hF, hOut, hUq⟩
  obtain ⟨-, hcE, ht2E, htdE, hπcE, hπsE, hInnE⟩ := hEs p l n ka K a s S₀ PL hH c0 C Gla ze T hOk
  obtain ⟨fi, hfi⟩ := hD p l n ka K a s S₀ PL hH c0 C Gla ze T hOk
  exact ⟨_, inferInstance, inferInstance, inferInstance, hcE, ht2E, htdE, _, hπcE, hπsE,
    sectionPullbackCusp T (towerPairSectionOfHyp hH) (fun _ => rfl), S₀, hS₀, hInnE, PL, hP,
    hFr p l n ka K a s S₀ PL hH c0 C Gla ze T hOk, fi, hfi⟩

end HR
end G
end PadicSections
