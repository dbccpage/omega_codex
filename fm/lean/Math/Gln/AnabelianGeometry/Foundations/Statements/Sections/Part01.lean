import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.ConstantCurves

noncomputable section

namespace PadicSections
namespace G
namespace SecGh

open B HR SecGH ConstantCurveSections

def Cl0G (k : Type) [Field k] {L A : Type} [Field L] [Algebra k L] [Field A] [Algebra L A] (r : ℕ)
    (T : IntermediateField L A) : Prop :=
  ∀ L' : IntermediateField L A, L' ≤ T → FiniteDimensional L L' →
    letI := GenRigAlg k L A L'
    ∀ y ∈ twT k L' A r (∅ : Set (HPlace k L')), (y : A) ∈ T

abbrev ioG (k : Type) [Field k] {L A : Type} [Field L] [Algebra k L] [Field A] [Algebra L A]
    (T : IntermediateField L A) : k →+* T :=
  (algebraMap L T).comp (algebraMap k L)

def SectionsDef6 : Prop :=
  ∀ (p d : ℕ) (k L A : Type) [Field k] [CharP k p] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (g n l : ℕ) (S : Fin n → HPlace k L) (T : IntermediateField L A),
    p.Prime → 1 ≤ d → IsAlgClosed k → (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) →
    IsHyperbolicCurveData k L A g S → IsGalois L T → l.Prime → l ≠ p → twT k L A l (Set.range S) ≤ T →
    (∀ r : ℕ, r.Prime → r ≠ p → Cl0G k r T) →
  ∀ ph : T ≃+* T, (∀ c : k, ph (ioG k T c) = ioG k T (c ^ (p ^ d))) →
    (∀ y : L, ∃ y' : L, ph (algebraMap L T y) = algebraMap L T y') →
    (∀ y' : L, ∃ y : L, ph (algebraMap L T y) = algebraMap L T y') →
    (∀ y : L, {z | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L T y) = z}.Finite) →
  ∀ V₁ V₂ : ValuationSubring T, V₁ ≠ ⊤ → V₂ ≠ ⊤ → (∀ c, ioG k T c ∈ V₁) → (∀ c, ioG k T c ∈ V₂) →
    (∀ y, ph y ∈ V₁ ↔ y ∈ V₁) → (∀ y, ph y ∈ V₂ ↔ y ∈ V₂) → V₁ = V₂

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A]

def EqW (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) (W : ValuationSubring T)
    (ev : W →+* HE.Cl K) : Prop :=
  (∀ x, constantsToIntermediateField (K := K) (p := p) T x ∈ W) ∧ (∀ g₁ y, s g₁ y ∈ W ↔ y ∈ W) ∧
    RingHom.ker ev = IsLocalRing.maximalIdeal W ∧
    ∀ g₁ (w w' : W), (w' : T) = s g₁ (w : T) → ev w' = g₁ (ev w)

def SectionsDef1 (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) (W : ValuationSubring T)
    (ev : W →+* HE.Cl K) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → ∀ (d : ℕ) (g₀ : HE.GK K), HE.Fr p g₀ u d →
  ∀ V : ValuationSubring T, V ≠ ⊤ → (∀ x, constantsToIntermediateField (K := K) (p := p) T x ∈ V) → (∀ y, s g₀ y ∈ V ↔ y ∈ V) →
    ∀ y, y ∈ V ↔ ∃ hy : y ∈ W, ev ⟨y, hy⟩ ∈ u

def SectionsDef2 (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T)) (W : ValuationSubring T)
    (ev : W →+* HE.Cl K) : Prop :=
  ∀ (W' : ValuationSubring T) (ev' : W' →+* HE.Cl K), EqW (K := K) (p := p) T s W' ev' →
    W' = W ∧ (W = ⊤ → ∃ e : ℕ,
      (∀ (w : W) (w' : W'), (w : T) = w' → ev' w' = (ev w) ^ (p ^ e)) ∨
      (∀ (w : W) (w' : W'), (w : T) = w' → ev w = (ev' w') ^ (p ^ e)))

def BijHyps (l g : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] {n : ℕ}
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  HomTHyps (K := K) (p := p) l g ka S T s PL ∧
    ∀ r : ℕ, r.Prime → r ≠ p → Cl0G (kF (K := K) p) r T

def SectionsDef5 : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    BijHyps (K := K) (p := p) l g ka S T s PL →
    ∀ W ev, EqW (K := K) (p := p) T s W ev →
      SectionsDef1 (K := K) (p := p) T s W ev ∧ SectionsDef2 (K := K) (p := p) T s W ev

def SectionsDef4 : Prop :=
  SectionsDef6 →
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    BijHyps (K := K) (p := p) l g ka S T s PL →
    ∀ W ev, EqW (K := K) (p := p) T s W ev → SectionsDef1 (K := K) (p := p) T s W ev

def SectionsDef3 : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A) (s : HE.GK K → (T ≃+* T))
    (PL : Set (ValuationSubring (HE.Cl K))),
    BijHyps (K := K) (p := p) l g ka S T s PL →
    (∀ W ev, EqW (K := K) (p := p) T s W ev → SectionsDef1 (K := K) (p := p) T s W ev) →
    ∀ W ev, EqW (K := K) (p := p) T s W ev → SectionsDef2 (K := K) (p := p) T s W ev

theorem homBij_of (hS : SectionsDef6) (hI : SectionsDef4) (hII : SectionsDef3) : SectionsDef5 := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ n S T s PL hy W ev hW
  have h1 := hI hS p l g ka K L A n S T s PL hy
  exact ⟨h1 W ev hW, hII p l g ka K L A n S T s PL hy h1 W ev hW⟩

def PwStmt : Prop :=
  ∀ (p d M : ℕ) (k F : Type) [Field k] [CharP k p] [Field F] [Algebra k F],
    p.Prime → 1 ≤ d → 1 ≤ M → IsAlgClosed k → (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) →
  ∀ ph : F ≃+* F, (∀ c : k, ph (algebraMap k F c) = algebraMap k F (c ^ (p ^ d))) →
    (∀ x : F, {y | ∃ m : ℕ, (⇑ph)^[m] x = y}.Finite) →
  ∀ ta : k ≃+* k, (∀ c : k, c ^ (p ^ (d * M)) = c → ta c = c) →
  ∃ be : F ≃+* F, (∀ c : k, be (algebraMap k F c) = algebraMap k F (ta c)) ∧
    ∀ Z : Finset F, ∃ m : ℕ, M ∣ m ∧ ∀ z ∈ Z, be z = (⇑ph)^[m] z

end SecGh
end G
end PadicSections
