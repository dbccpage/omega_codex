import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveTowers.HigherGenusLevel
noncomputable section
open Classical
namespace PadicSections.G.MvA3
open PadicSections.G.Mv
def twG (k F A : Type) [Field k] [Field F] [Field A] [Algebra k F] [Algebra F A] (Sg : Set ℕ) (τ : ℕ)
    (S : Set (B.HPlace k F)) : IntermediateField F A :=
  ⨆ E : {E : IntermediateField F A // FiniteDimensional F E ∧ IsGalois F E ∧
    (∀ r : ℕ, r.Prime → r ∣ Module.finrank F E → r ∈ Sg) ∧ PadicSections.G.twUnramOff k F A S E ∧
    ∀ W : ValuationSubring E, W ≠ ⊤ → (∀ c : k, algebraMap F E (algebraMap k F c) ∈ W) →
      Nat.Coprime (PadicSections.G.galoisInertiaSet F E W).ncard τ}, E.1
def AGt : Prop := ∀ (p l : ℕ) (K k F A : Type) [Field K] [Field k] [Field F] [Field A] [Algebra K k]
    [Algebra k F] [Algebra F A] [CharP k p] (F₀ : Subfield F) (Sg : Set ℕ) (τ : ℕ) (S : Set (B.HPlace k F)),
    p.Prime → PadicSections.G.twBase k F A l →
  ∀ [Algebra k (twG k F A Sg τ S)] [IsScalarTower k F (twG k F A Sg τ S)],
    (l ∈ Sg → Nat.Coprime l τ → Tow k F (twG k F A Sg τ S) l S) ∧
    (ZarhinThetaJacobians.Kf (k := k) K F₀ → KpS K F₀ S → LfX K k (twG k F A Sg τ S) F₀) ∧
    (p ∈ Sg → Nat.Coprime p τ → ∀ E : IntermediateField F (twG k F A Sg τ S), FiniteDimensional F E →
      ∀ f : E, (∀ W : B.HPlace k E, ¬ PadicSections.G.twOverSet k F S E W.1 → f ∈ W.1) →
        ∃ z : twG k F A Sg τ S, z ^ p - z = (f : twG k F A Sg τ S))
def Hmf (p : ℕ) (k : Type) {F F' : Type} (X X' : Type) [Field k] [Field F] [Field F'] [Field X] [Field X']
    [Algebra F X] [Algebra F' X'] [Algebra k X] [Algebra k X'] (F₀ : Subfield F) (F₀' : Subfield F') : Prop :=
  ∀ φ : PiX X F₀ →* PiX X' F₀',
    (∀ (g : PiX X F₀) (c c' : k), (g : RingAut X) (algebraMap k X c) = algebraMap k X c' →
      (φ g : RingAut X') (algebraMap k X' c) = algebraMap k X' c') →
    (∀ y : X', ∃ J : Finset X, ∀ g : PiX X F₀, (∀ x ∈ J, (g : RingAut X) x = x) → (φ g : RingAut X') y = y) →
    (∃ J : Finset X', ∀ σ : PiX X' F₀', (∀ x : F', (σ : RingAut X') (algebraMap F' X' x) = algebraMap F' X' x) →
      (∀ y ∈ J, (σ : RingAut X') y = y) →
      ∃ g : PiX X F₀, (∀ x : F, (g : RingAut X) (algebraMap F X x) = algebraMap F X x) ∧ φ g = σ) →
  ∃ (e : ℕ) (ψ : X' →+* X), (∀ c : k, ψ (algebraMap k X' c) = algebraMap k X c ^ p ^ e) ∧
    ∀ (g : PiX X F₀) (y : X'), (g : RingAut X) (ψ y) = ψ ((φ g : RingAut X') y)
def GaloisCoverTowerTheorem : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' A A' : Type) [Field F] [Field F'] [Field A] [Field A']
    [Algebra k F] [Algebra k F'] [Algebra F A] [Algebra F' A'] (F₀ : Subfield F) (F₀' : Subfield F')
    (Sg Sg' : Set ℕ) (τ τ' : ℕ) (S : Set (B.HPlace k F)) (S' : Set (B.HPlace k F')),
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l →
    ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' → KpS K F₀ S → l ∈ Sg → l ∈ Sg' →
    Nat.Coprime l τ → Nat.Coprime l τ' →
    ((∃ S'' ⊆ S', PadicSections.G.twHypS S'' ∧ MoS k F' S'') ∨
      (Infinite K ∧ S'.Nonempty ∧ p ∈ Sg' ∧ Nat.Coprime p τ')) →
  ∀ [Algebra k (twG k F A Sg τ S)] [IsScalarTower k F (twG k F A Sg τ S)]
    [Algebra k (twG k F' A' Sg' τ' S')] [IsScalarTower k F' (twG k F' A' Sg' τ' S')],
    Hmf p k (twG k F A Sg τ S) (twG k F' A' Sg' τ' S') F₀ F₀'
end PadicSections.G.MvA3
