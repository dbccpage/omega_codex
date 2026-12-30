import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.Reduction

noncomputable section

namespace PadicSections.G

open B

abbrev GenRigAlg (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (N : IntermediateField L A) : Algebra k N :=
  ((algebraMap L N).comp (algebraMap k L)).toAlgebra

def GenRigPicTriv (K F : Type) [Field K] [Field F] [Algebra K F] (l : ℕ) (s : ConstantPreservingAut₃ K F) : Prop :=
  ∀ (n : ℕ) (D : HDiv K F), HDiv.deg D = 0 → (l ^ n) • D ∈ Prin K F →
    HDiv.push s D - D ∈ Prin K F

def FiniteLayerIsFunctionField : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → B.IsFunField k L →
  ∀ N : IntermediateField L A, FiniteDimensional L N →
    letI := GenRigAlg k L A N
    B.IsFunField k N

def KummerLayerAutTrivialOnTorsion : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ (p l : ℕ), p.Prime → CharP k p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (S : Set (HPlace k L)), twHypS (k := k) (L := L) S →
  ∀ σ : twT k L A l S ≃+* twT k L A l S,
    (∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c)) →
    (∀ x : L, ∃ y : L, σ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, σ.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ (δ : towerGaloisGroup₂ k L A l S) (a : twT k L A l S), σ (δ a) = δ (σ a)) →
  ∀ N : IntermediateField L A, GenRigLayer l S N → GenRigGood k L A N →
    (∀ a : twT k L A l S, ((a : A) ∈ N ↔ ((σ a : twT k L A l S) : A) ∈ N)) →
    letI := GenRigAlg k L A N
    ∃ s : ConstantPreservingAut₃ k N,
      (∀ (a : twT k L A l S) (ha : (a : A) ∈ N),
        ((s.σ ⟨(a : A), ha⟩ : N) : A) = ((σ a : twT k L A l S) : A)) ∧
      (∀ c : k, s.σ (algebraMap k N c) = algebraMap k N c) ∧
      GenRigPicTriv k N l s

def AutTrivialOnTorsionIsOne : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F →
  ∀ (p l : ℕ), p.Prime → CharP K p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ g : ℤ, 2 ≤ g → IsGenus K F g →
  ∀ s : ConstantPreservingAut₃ K F, (∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c) →
    GenRigPicTriv K F l s → ∀ x : F, s.σ x = x

theorem genRigLayer_of (hF : FiniteLayerIsFunctionField) (hK : KummerLayerAutTrivialOnTorsion) (hO : AutTrivialOnTorsionIsOne) :
    RigidityOnHigherGenusLayer := by
  intro k L A _ _ _ _ _ hk hA halg hL p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN hg hkeep a ha
  letI := GenRigAlg k L A N
  obtain ⟨s, hs1, hs2, hs3⟩ :=
    hK k L A hk hA halg hL p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN hg hkeep
  obtain ⟨g, hg2, hgen⟩ := hg
  have hfun := hF k L A hk hL N hN.2.1
  have := hO k N hk hfun p l hp hc hl hlp hPic g hg2 hgen s hs2 hs3 ⟨(a : A), ha⟩
  apply Subtype.ext
  rw [← hs1 a ha, this]

end PadicSections.G
