import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement

noncomputable section

namespace PadicSections
namespace G
namespace TowerLiftWithoutModel

open B HR

def IsSolutionOverOpenImage {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (l g : ℕ) {n : ℕ} (π : E →* HE.GK K) (F Ga0 : Subgroup E) (c : Fin n → F)
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L) : Prop :=
  IsHyperbolicCurveData (HE.Cl K) L A g S ∧ IsInertiaMarking F c l S al ∧
  (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
  (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L ((g₁ : HE.GK K) x)) ∧
  (∀ x : L, IsOpen {g₁ : Ga0.map π | mA g₁ x = x}) ∧
  (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧
  ∀ (g₁ : Ga0.map π) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
    (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
    ∃ e ∈ Ga0, π e = g₁ ∧ MarkingIntertwinesConj F l S gh al e

def SolutionUniqueOverOpenImage : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K), Continuous π →
  ∀ (F Ga0 : Subgroup E), IsOpen ((Ga0.map π : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (Ga0.map π).Normal → Ga0 ⊓ π.ker = F →
  ∀ (c : Fin n → F),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HE.Cl K) L') (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* F)
    (mA' : Ga0.map π → L' ≃+* L'),
  IsSolutionOverOpenImage l g π F Ga0 c L A S al mA → IsSolutionOverOpenImage l g π F Ga0 c L' A' S' al' mA' → ¬ CurveSolutionUniqueness.HasModel p L S →
  ∃ (e : ℕ) (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) ∧
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) ∧
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    (∃ f : F, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → ((al' σ' : F) : E) = f * (al σ : E) * f⁻¹) ∧
    ∀ (g₁ : Ga0.map π) (y : L), thL (mA g₁ y) = mA' g₁ (thL y)

def TowerAutExtends : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
  ∀ m : L ≃+* L,
    (∀ c : k, ∃ c' : k, m (algebraMap k L c) = algebraMap k L c') →
    (∀ c : k, ∃ c' : k, m.symm (algebraMap k L c) = algebraMap k L c') →
    (∀ V ∈ S, ∃ V' ∈ S, V'.1 = V.1.comap m.toRingHom) →
    (∀ V ∈ S, ∃ V' ∈ S, V'.1 = V.1.comap m.symm.toRingHom) →
    ∃ gh : twT k L A l S ≃+* twT k L A l S, ∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (m x)

def TowerPlaceExists : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
  ∀ V : HPlace k L, ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L _) = V.1

def InertiaGeneratorInfiniteOrder : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → twHypS S → ∀ z : ℕ → k, twRoots k l z →
  ∀ W : towerPlace k L A l S, twOverSet k L S _ W.1 →
  ∀ si : towerGaloisGroup₂ k L A l S, twCan z W si → ∀ m : ℕ, si ^ m = 1 → m = 0

end TowerLiftWithoutModel
end G
end PadicSections
