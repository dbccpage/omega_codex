import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def matchesPlacesByInertia {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) : Prop :=
  (∀ W, (twStab W).map al.toMonoidHom = twStab (be W)) ∧
  ∀ (σ : fullTowerGaloisGroup k L A l) (W W₂ : fullTowerPlace k L A l),
    W₂.1 = W.1.comap (σ.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l) →
    (be W₂).1 = (be W).1.comap ((al σ).symm : maximalProLExtension k' L' A' l →+* maximalProLExtension k' L' A' l)

def towerPairHypotheses (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) : Prop :=
  p.Prime ∧ l.Prime ∧ l ≠ p ∧ fullTowerHypotheses p l k L A ∧ fullTowerHypotheses p l k' L' A' ∧
    fullTowerPreservesInertia al ∧ fullTowerPreservesGenusTorsion p al

def isEquivariantTowerIso {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l) : Prop :=
  (∀ c : k, ∃ c' : k', th (algebraMap L _ (algebraMap k L c)) = algebraMap L' _ (algebraMap k' L' c')) ∧
  (∀ c' : k', ∃ c : k, th (algebraMap L _ (algebraMap k L c)) = algebraMap L' _ (algebraMap k' L' c')) ∧
  ∀ (g : fullTowerGaloisGroup k L A l) (x : maximalProLExtension k L A l), al g (th x) = th (g x)

def GeometricTowerReconstruction : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    ∃ th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l, isEquivariantTowerIso al th

def PlacesMatchedByInertia : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    ∃ be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l, matchesPlacesByInertia al be

def TowerIsoOfMatchedPlaces : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    ∀ be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l, matchesPlacesByInertia al be →
    ∃ th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l, isEquivariantTowerIso al th

theorem geometricTowerReconstruction_of_halves (hA : PlacesMatchedByInertia) (hB : TowerIsoOfMatchedPlaces) : GeometricTowerReconstruction := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al h
  obtain ⟨be, hb⟩ := hA p l k L A k' L' A' al h
  exact hB p l k L A k' L' A' al h be hb

end G
end PadicSections

end
