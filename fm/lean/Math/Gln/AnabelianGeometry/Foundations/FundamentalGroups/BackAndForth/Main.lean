import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def towerAutAgree {S S' : Set (HPlace k L)} (g' : towerGaloisGroup₂ k L A l S') (g : towerGaloisGroup₂ k L A l S) : Prop :=
  ∀ (y : A) (h' : y ∈ twT k L A l S') (h : y ∈ twT k L A l S),
    ((g' ⟨y, h'⟩ : twT k L A l S') : A) = g ⟨y, h⟩

def allInertiaGroups (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) :
    Set (Subgroup (towerGaloisGroup₂ k L A l Set.univ)) :=
  {I | ∃ W : towerPlace k L A l Set.univ, I = twStab W}

def preservesInertia (al : towerGaloisGroup₂ k L A l Set.univ ≃ₜ* towerGaloisGroup₂ k' L' A' l Set.univ) : Prop :=
  ∀ I : Subgroup (towerGaloisGroup₂ k L A l Set.univ),
    I ∈ allInertiaGroups k L A l ↔ I.map al.toMulEquiv.toMonoidHom ∈ allInertiaGroups k' L' A' l

def preservesGenusAndTorsion (p : ℕ) (al : towerGaloisGroup₂ k L A l Set.univ ≃ₜ* towerGaloisGroup₂ k' L' A' l Set.univ) : Prop :=
  ∀ H : Subgroup (towerGaloisGroup₂ k L A l Set.univ), IsOpen (H : Set (towerGaloisGroup₂ k L A l Set.univ)) →
    letI := layerConstantAlgebra H
    letI := layerConstantAlgebra (H.map al.toMulEquiv.toMonoidHom)
    (∀ g : ℤ, IsGenus k (towerLayerField H) g ↔ IsGenus k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) g) ∧
    Nat.card (Pic0Tors k (towerLayerField H) p) =
      Nat.card (Pic0Tors k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) p) ∧
    Nat.card (Pic0Tors k (towerLayerField H) l) =
      Nat.card (Pic0Tors k' (towerLayerField (H.map al.toMulEquiv.toMonoidHom)) l)

variable (k L A k' L' A' l) in
structure towerMatchChain where
  S : ℕ → Set (HPlace k L)
  S' : ℕ → Set (HPlace k' L')
  Q : ℕ → ℕ
  ph : ∀ j, twT k L A l (S j) ≃+* twT k L A l (S j)
  ps : ∀ j, twT k' L' A' l (S' j) ≃+* twT k' L' A' l (S' j)
  al : ∀ j, towerGaloisGroup₂ k L A l (S j) ≃ₜ* towerGaloisGroup₂ k' L' A' l (S' j)
  mono : ∀ j, S j ⊆ S (j + 1)
  mono' : ∀ j, S' j ⊆ S' (j + 1)
  mat : ∀ j, twMatch (S j) (S' j) (Q j) (ph j) (ps j) (al j)
  ovr : ∀ j, towerIsoLiesOver (al (j + 1)) (al j)
  all : ∀ V, ∃ j, V ∈ S j
  all' : ∀ V, ∃ j, V ∈ S' j

def PlacesCountable : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → PadicSections.V.IsAlgebraicOverFiniteField k →
    IsFunField k L → Countable (HPlace k L)

def ExistsMatchChain : Prop :=
  matchExtendsByPlace → matchSymmetric → PlacesCountable →
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ) (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∃ C : towerMatchChain k L A k' L' A' l, C.S 0 = S ∧ C.S' 0 = S' ∧ towerIsoLiesOver (C.al 0) al

def MatchChainLimit : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ) (C : towerMatchChain k L A k' L' A' l),
    ∃ al' : towerGaloisGroup₂ k L A l Set.univ ≃ₜ* towerGaloisGroup₂ k' L' A' l Set.univ,
      (∀ j, towerIsoLiesOver al' (C.al j)) ∧ preservesInertia al'

def LimitPreservesRanks : Prop :=
  matchGenusTorsionRanks →
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ) (C : towerMatchChain k L A k' L' A' l)
    (al' : towerGaloisGroup₂ k L A l Set.univ ≃ₜ* towerGaloisGroup₂ k' L' A' l Set.univ),
    (∀ j, towerIsoLiesOver al' (C.al j)) → ∀ p : ℕ, CharP k p → preservesGenusAndTorsion p al'

def TowerAutRestriction : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (g' : towerGaloisGroup₂ k L A l Set.univ), ∃ g : towerGaloisGroup₂ k L A l S, towerAutAgree g' g

def TowerLeFullTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (y : A), y ∈ twT k L A l S → y ∈ twT k L A l Set.univ

def TowerBackAndForth : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ) (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatch S S' Q ph ps al →
    ∃ al' : towerGaloisGroup₂ k L A l Set.univ ≃ₜ* towerGaloisGroup₂ k' L' A' l Set.univ,
      towerIsoLiesOver al' al ∧ preservesInertia al' ∧ ∀ p : ℕ, CharP k p → preservesGenusAndTorsion p al'

theorem towerBackAndForth_of_chain_limit (hst : matchExtendsByPlace) (hsy : matchSymmetric) (hrk : matchGenusTorsionRanks) (hco : PlacesCountable)
    (hch : ExistsMatchChain) (hlim : MatchChainLimit) (hr : LimitPreservesRanks) (hre : TowerAutRestriction) (hmo : TowerLeFullTower) :
    TowerBackAndForth := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l S S' Q ph ps al hm
  obtain ⟨C, -, h0', hC⟩ := hch hst hsy hco k L A k' L' A' l S S' Q ph ps al hm
  obtain ⟨al', hov, hin⟩ := hlim k L A k' L' A' l C
  refine ⟨al', ?_, hin, hr hrk k L A k' L' A' l C al' hov⟩
  intro g' g hres y hy' hy
  obtain ⟨g₀, hg₀⟩ := hre k L A l (C.S 0) g'
  have h1 : ∀ (y : A) (hp : y ∈ twT k L A l (C.S 0)) (h : y ∈ twT k L A l S),
      ((g₀ ⟨y, hp⟩ : twT k L A l (C.S 0)) : A) = g ⟨y, h⟩ := by
    intro y hp h
    rw [← hg₀ y (hmo k L A l _ y hp) hp]
    exact hres y _ h
  have hmem : y ∈ twT k' L' A' l (C.S' 0) := by rw [h0']; exact hy
  rw [hov 0 g' g₀ hg₀ y hy' hmem]
  exact hC g₀ g h1 y hmem hy

end G
end PadicSections

end
