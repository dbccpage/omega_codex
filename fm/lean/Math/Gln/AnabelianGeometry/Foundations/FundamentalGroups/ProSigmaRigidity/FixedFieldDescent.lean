import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.IntermediateConstants
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.TameFiniteRamification
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def sigmaFixedLayer (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (Si : Set ℕ)
    (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) : IntermediateField L A :=
  (IntermediateField.fixedField N).map (sgT k L A Si S).val

instance fixedLayer_algebra (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) :
    Algebra k (sigmaFixedLayer k L A Si S N) :=
  intermediateFieldConstAlgebra k L A (sigmaFixedLayer k L A Si S N)

instance fixedLayer_isScalarTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) :
    IsScalarTower k L (sigmaFixedLayer k L A Si S N) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def fixedLayerPlacesOver (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (Si : Set ℕ)
    (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) : Set (HPlace k (sigmaFixedLayer k L A Si S N)) :=
  {P | ∃ V ∈ S, P.1.comap (algebraMap L (sigmaFixedLayer k L A Si S N)) = V.1}

def PlaceStabilizerFixesSigmaTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], IsAlgClosed k →
    IsFunField k L → Algebra.IsAlgebraic L A →
  ∀ (Si : Set ℕ) (S : Set (HPlace k L)) (σ : A ≃ₐ[L] A) (O : ValuationSubring A), O ≠ ⊤ →
    (∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) → ¬ twOverSet k L S A O →
    (∀ a, σ a ∈ O ↔ a ∈ O) → ∀ x ∈ sgT k L A Si S, σ x = x

def FixedLayerGaloisUnramified : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], IsAlgClosed k →
    IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A →
  ∀ (Si : Set ℕ) (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)), N.Normal →
    IsOpen (N : Set (sigmaGaloisGroup k L A Si S)) →
    FiniteDimensional L (sigmaFixedLayer k L A Si S N) ∧ IsGalois L (sigmaFixedLayer k L A Si S N) ∧
      IsSigmaNumber Si (Module.finrank L (sigmaFixedLayer k L A Si S N)) ∧
      twUnramOff k L A S (sigmaFixedLayer k L A Si S N)

def FixedLayerGoingDown : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], IsAlgClosed k →
    IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A →
  ∀ (l : ℕ) (Si : Set ℕ), l.Prime → l ∈ Si →
  ∀ (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)), N.Normal →
    IsOpen (N : Set (sigmaGaloisGroup k L A Si S)) →
  ∀ M : IntermediateField (sigmaFixedLayer k L A Si S N) A, FiniteDimensional (sigmaFixedLayer k L A Si S N) M →
    IsGalois (sigmaFixedLayer k L A Si S N) M →
    (∃ a : ℕ, Module.finrank (sigmaFixedLayer k L A Si S N) M = l ^ a) →
    twUnramOff k (sigmaFixedLayer k L A Si S N) A (fixedLayerPlacesOver k L A Si S N) M →
  ∀ x ∈ M, ∃ hx : x ∈ sgT k L A Si S, ∀ r ∈ ProPrimeResidualSubgroup l N, r ⟨x, hx⟩ = ⟨x, hx⟩

def FixedLayerGoingUp : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], IsAlgClosed k →
    IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A →
  ∀ (l : ℕ) (Si : Set ℕ), l.Prime → l ∈ Si →
  ∀ (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)), N.Normal →
    IsOpen (N : Set (sigmaGaloisGroup k L A Si S)) →
  ∀ x : sgT k L A Si S, (∀ r ∈ ProPrimeResidualSubgroup l N, r x = x) →
    (x : A) ∈ twT k (sigmaFixedLayer k L A Si S N) A l (fixedLayerPlacesOver k L A Si S N)

def FixedLayerIsFunctionField : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], IsAlgClosed k →
    IsFunField k L →
  ∀ (Si : Set ℕ) (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)),
    FiniteDimensional L (sigmaFixedLayer k L A Si S N) → IsFunField k (sigmaFixedLayer k L A Si S N)

def FixedLayerPlacesHyp : Prop :=
  ∀ (p : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], p.Prime →
    IsAlgClosed k → CharP k p → IsFunField k L → (∃ g : ℤ, IsGenus k L g) →
  ∀ (Si : Set ℕ) (S : Set (HPlace k L)), p ∉ Si → twHypS (k := k) (L := L) S →
  ∀ N : Subgroup (sigmaGaloisGroup k L A Si S), FiniteDimensional L (sigmaFixedLayer k L A Si S N) →
    IsGalois L (sigmaFixedLayer k L A Si S N) → IsSigmaNumber Si (Module.finrank L (sigmaFixedLayer k L A Si S N)) →
    IsFunField k (sigmaFixedLayer k L A Si S N) →
    twHypS (k := k) (L := sigmaFixedLayer k L A Si S N) (fixedLayerPlacesOver k L A Si S N)

def FixedLayerRestrictionHom : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) (Si : Set ℕ)
    (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)), N.Normal → IsOpen (N : Set (sigmaGaloisGroup k L A Si S)) →
    (∀ a : A, a ∈ twT k (sigmaFixedLayer k L A Si S N) A l (fixedLayerPlacesOver k L A Si S N) ↔
      ∃ h : a ∈ sgT k L A Si S, ∀ r ∈ ProPrimeResidualSubgroup l N, r ⟨a, h⟩ = ⟨a, h⟩) →
    ∃ ρ : sigmaGaloisGroup k L A Si S →* RingAut (twT k (sigmaFixedLayer k L A Si S N) A l (fixedLayerPlacesOver k L A Si S N)),
      (∀ σ (c : k), ρ σ (algebraMap (sigmaFixedLayer k L A Si S N) _ (algebraMap k _ c)) =
        algebraMap (sigmaFixedLayer k L A Si S N) _ (algebraMap k _ c)) ∧
      (∀ σ (x : sigmaFixedLayer k L A Si S N), ∃ y : sigmaFixedLayer k L A Si S N,
        ρ σ (algebraMap (sigmaFixedLayer k L A Si S N) _ x) = algebraMap (sigmaFixedLayer k L A Si S N) _ y) ∧
      (∀ δ : towerGaloisGroup₂ k (sigmaFixedLayer k L A Si S N) A l (fixedLayerPlacesOver k L A Si S N), ∃ τ ∈ N, ∀ a, δ a = ρ τ a) ∧
      (∀ σ, (∀ a, ρ σ a = a) ↔ σ ∈ ProPrimeResidualSubgroup l N)

end ProSigmaTower
end G
end PadicSections

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

theorem mem_tower_fixedLayer_iff (hD : FixedLayerGoingDown) (hU : FixedLayerGoingUp) (k L A : Type) [Field k] [Field L]
    [Algebra k L] [Field A] [Algebra L A] (hk : IsAlgClosed k) (hF : IsFunField k L) (hA : IsAlgClosed A)
    (halg : Algebra.IsAlgebraic L A) (l : ℕ) (Si : Set ℕ) (hl : l.Prime) (hlSi : l ∈ Si)
    (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) (hN : N.Normal)
    (hNo : IsOpen (N : Set (sigmaGaloisGroup k L A Si S))) (a : A) :
    a ∈ twT k (sigmaFixedLayer k L A Si S N) A l (fixedLayerPlacesOver k L A Si S N) ↔
      ∃ h : a ∈ sgT k L A Si S, ∀ r ∈ ProPrimeResidualSubgroup l N, r ⟨a, h⟩ = ⟨a, h⟩ := by
  constructor
  · intro ha
    have hle : sigmaFixedLayer k L A Si S N ≤ (IntermediateField.fixedField (ProPrimeResidualSubgroup l N)).map (sgT k L A Si S).val := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, fun r => ?_, rfl⟩
      have hRN : ProPrimeResidualSubgroup l N ≤ N := by
        have h1 : (N.subgroupOf N).Normal := by rw [Subgroup.subgroupOf_self]; exact Subgroup.normal_top
        have h2 : IsOpen ((N.subgroupOf N : Set N)) := by
          rw [Subgroup.subgroupOf_self, Subgroup.coe_top]; exact isOpen_univ
        have h3 : ∃ a : ℕ, (N.subgroupOf N).index = l ^ a := ⟨0, by rw [Subgroup.subgroupOf_self, Subgroup.index_top]; simp⟩
        exact iInf₂_le N ⟨le_rfl, h1, h2, h3⟩
      exact hx ⟨r.1, hRN r.2⟩
    have := proLTower_le_of_forall_unramified l (fixedLayerPlacesOver k L A Si S N) (IntermediateField.extendScalars hle)
      (fun E hE y hy => by
        obtain ⟨h, hr⟩ := hD k L A hk hF hA halg l Si hl hlSi S N hN hNo E hE.1 hE.2.1 hE.2.2.1 hE.2.2.2 y hy
        rw [IntermediateField.mem_extendScalars]
        exact ⟨⟨y, h⟩, fun r => hr r.1 r.2, rfl⟩) a ha
    rw [IntermediateField.mem_extendScalars] at this
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x.2, fun r hr => hx ⟨r, hr⟩⟩
  · rintro ⟨h, hr⟩
    exact hU k L A hk hF hA halg l Si hl hlSi S N hN hNo ⟨a, h⟩ hr

theorem openNormalSubgroupLayer_of_fixedLayer (hB : FixedLayerGaloisUnramified) (hD : FixedLayerGoingDown) (hU : FixedLayerGoingUp)
    (hE1 : FixedLayerIsFunctionField) (hE2 : FixedLayerPlacesHyp) (hR : FixedLayerRestrictionHom) : OpenNormalSubgroupLayer := by
  intro p l g n Si hp hl hpl hSi hlSi hpSi hn k L A _ _ _ _ _ hk hc S hC N hN hNo
  obtain ⟨hF, hG, -, hHyp, hA, halg⟩ := hC
  obtain ⟨hfd, hgal, hsi, -⟩ := hB k L A hk hF hA halg Si (Set.range S) N hN hNo
  have hFun := hE1 k L A hk hF Si (Set.range S) N hfd
  refine ⟨sigmaFixedLayer k L A Si (Set.range S) N, inferInstance, inferInstance, inferInstance,
    fixedLayerPlacesOver k L A Si (Set.range S) N, hA, Algebra.IsAlgebraic.tower_top (K := L) _, hFun,
    hE2 p k L A hp hk hc hF ⟨g, hG⟩ Si (Set.range S) hpSi hHyp N hfd hgal hsi hFun, ?_⟩
  exact hR k L A l Si (Set.range S) N hN hNo
    (mem_tower_fixedLayer_iff hD hU k L A hk hF hA halg l Si hl hlSi (Set.range S) N hN hNo)

end ProSigmaTower
end G
end PadicSections
