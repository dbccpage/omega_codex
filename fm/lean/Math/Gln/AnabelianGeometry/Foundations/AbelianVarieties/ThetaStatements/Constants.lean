import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B

section Forms

variable {K k F : Type} [Field K] [Field k] [Field F] [Algebra K k] [Algebra k F]

def cK (c : K) : F := algebraMap k F (algebraMap K k c)

def FixesSubfieldActsOnConstants (F₀ : Subfield F) (d : k ≃ₐ[K] k) (s : ConstantPreservingAut₃ k F) : Prop :=
  (∀ x ∈ F₀, s.σ x = x) ∧ ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (d c)

variable (K) in
def Kf (F₀ : Subfield F) : Prop :=
  ((∀ c : K, (cK (k := k) c : F) ∈ F₀) ∧
      ∃ s : Finset F, Subfield.closure (Set.range (cK (k := k) : K → F) ∪ ↑s) = F₀) ∧
    Subfield.closure (Set.range (algebraMap k F) ∪ ↑F₀) = ⊤ ∧
    ∀ d : k ≃ₐ[K] k, ∃ s : ConstantPreservingAut₃ k F, FixesSubfieldActsOnConstants F₀ d s

end Forms

section Maps

variable {k F E F' : Type} [Field k] [Field F] [Field E] [Field F'] [Algebra k F] [Algebra k E]
  [Algebra k F']

def IsDivisorPullback₂ (a : F →ₐ[k] E) (D : HDiv k F) (D' : HDiv k E) : Prop :=
  ∀ (W : HPlace k E) (V : HPlace k F) (t : F) (u : E),
    W.1.comap a.toRingHom = V.1 → IsUnif V t → IsUnif W u →
      W.1.valuation (a t) ^ D V = W.1.valuation u ^ D' W

open Classical in
def IsDivisorPushforward (b : F' →ₐ[k] E) (D' : HDiv k E) (D'' : HDiv k F') : Prop :=
  ∀ V : HPlace k F', D'' V = D'.sum fun W n => if W.1.comap b.toRingHom = V.1 then n else 0

end Maps

def ZarhinJacobianStatement : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F'), l ≠ p →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → IsFunField k F → IsFunField k F' →
    Kf (k := k) K F₀ → Kf (k := k) K F₀' →
    ∀ φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F',
      (∀ (d : k ≃ₐ[K] k) (s : ConstantPreservingAut₃ k F) (s' : ConstantPreservingAut₃ k F'), FixesSubfieldActsOnConstants F₀ d s → FixesSubfieldActsOnConstants F₀' d s' →
        ∀ x y : AddCommGroup.primaryComponent (Pic k F) l, y.1 = Pic.push s x.1 →
          φ y = Pic.push s' (φ x)) →
      ∀ n : ℕ, ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)),
        (∀ i, IsFunField k (E i)) ∧ ∃ (a : ∀ i, F →ₐ[k] E i) (b : ∀ i, F' →ₐ[k] E i) (c : Fin r → ℤ),
          ∀ (x : AddCommGroup.primaryComponent (Pic k F) l) (D : HDiv k F) (D' : ∀ i, HDiv k (E i))
            (D'' : Fin r → HDiv k F'), l ^ n • x = 0 → x.1 = QuotientAddGroup.mk D →
            (∀ i, IsDivisorPullback₂ (a i) D (D' i) ∧ IsDivisorPushforward (b i) (D' i) (D'' i)) →
            φ x = QuotientAddGroup.mk (∑ i, c i • D'' i)

def PuE : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E],
    IsFunField k F → IsFunField k E → ∀ (a : F →ₐ[k] E) (D : HDiv k F), ∃ D' : HDiv k E, IsDivisorPullback₂ a D D'

def PhE : Prop :=
  ∀ (k F' E : Type) [Field k] [Field F'] [Field E] [Algebra k F'] [Algebra k E],
    IsFunField k F' → IsFunField k E → ∀ (b : F' →ₐ[k] E) (D' : HDiv k E), ∃ D'' : HDiv k F', IsDivisorPushforward b D' D''

end PadicSections.G.ZarhinThetaJacobians
