import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.OpenMaps

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def Add.ArtinSystemRelation {K : Type} [Field K] (p : ℕ) {E : Type} (S0 : Set (ValuationSubring K))
    (e : ValuationSubring (HE.Cl K) → ℕ → Set E) : Set (HE.GK K × E) :=
  {q | ∃ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∃ m : ℕ, HE.Fr p q.1 u m ∧ q.2 ∈ e u m}

def OpenMapOfArtinFrobeniusSystem : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T → Add.HasProductEquationRoots (K := K) (p := p) S T →
  ∀ S0 : Set (ValuationSubring K), S0.Finite →
  ∀ e : ValuationSubring (HE.Cl K) → ℕ → Set (TowerAutomorphismGroup L0 T),
    (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ (g : HE.GK K) (m : ℕ), HE.Fr p g u m →
      (e u m).Nonempty ∧ ∀ x ∈ e u m, LiftsOnConstants (K := K) (p := p) x g) →
    (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ (m a : ℕ) (x : TowerAutomorphismGroup L0 T), 1 ≤ a → x ∈ e u m → x ^ a ∈ e u (a * m)) →
    (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ (m : ℕ) (x : TowerAutomorphismGroup L0 T), x ∈ e u m → ∀ (ga : TowerAutomorphismGroup L0 T) (s : HE.GK K),
      LiftsOnConstants (K := K) (p := p) ga s → ga * x * ga⁻¹ ∈ e (HE.act s u) m) →
  ∀ F0 : Subgroup (TowerAutomorphismGroup L0 T), ArtinConditionConstantRelation (K := K) (p := p) L0 T (Add.ArtinSystemRelation p S0 e) F0 →
    ∃ om : HE.GK K →* TowerAutomorphismGroup L0 T, Continuous om ∧ (∀ g, LiftsOnConstants (K := K) (p := p) (om g) g) ∧ Add.PiOut (K := K) om ∧
      ∀ q ∈ Add.ArtinSystemRelation p S0 e, IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (om q.1) q.2


def Add.EOf {K : Type} [Field K] (p : ℕ) {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] {T : IntermediateField L A}
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (u : ValuationSubring (HE.Cl K)) (m : ℕ) : Set (TowerAutomorphismGroup L0 T) :=
  {x | ∃ g : HE.GK K, HE.Fr p g u m ∧ IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (om g) x}

def ArtinSystemOfOpenMap : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ (g : HE.GK K) (m : ℕ), HE.Fr p g u m →
      (Add.EOf p om u m).Nonempty ∧ ∀ x ∈ Add.EOf p om u m, LiftsOnConstants (K := K) (p := p) x g) ∧
    (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ (m a : ℕ) (x : TowerAutomorphismGroup L0 T), 1 ≤ a → x ∈ Add.EOf p om u m → x ^ a ∈ Add.EOf p om u (a * m)) ∧
    (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ (m : ℕ) (x : TowerAutomorphismGroup L0 T), x ∈ Add.EOf p om u m → ∀ (ga : TowerAutomorphismGroup L0 T) (s : HE.GK K),
      LiftsOnConstants (K := K) (p := p) ga s → ga * x * ga⁻¹ ∈ Add.EOf p om (HE.act s u) m) ∧
    ∃ F1 : Subgroup (TowerAutomorphismGroup L0 T), ArtinConditionConstantRelation (K := K) (p := p) L0 T (Add.ArtinSystemRelation p S0 (Add.EOf p om)) F1

end G
end PadicSections
