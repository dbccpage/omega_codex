import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.Defs

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

section H
variable {k F A F' A' : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]
  [Field F'] [Algebra k F'] [Field A'] [Algebra F' A']

variable (A A') in
def IsSemilinearIntertwiner (p l e : ℕ) {F₀ : Subfield F} {F₀' : Subfield F'} (ψ : TT k A' F' l →+* TT k A F l)
    (φ : PiG k A l F₀ →* PiG k A' l F₀') : Prop :=
  (∀ c : k, ψ (cT A' l c) = cT A l c ^ p ^ e) ∧
    ∀ (g : PiG k A l F₀) (y : TT k A' F' l),
      (g : RingAut (TT k A F l)) (ψ y) = ψ ((φ g : RingAut (TT k A' F' l)) y)
end H
def MapUniqueUpToFrobenius : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F') (A A' : Type) [Field A] [Algebra F A]
    [Field A'] [Algebra F' A'] (g' : ℕ), l ≠ p →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l →
    ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' → IsGenus k F' g' → 2 ≤ g' → IsNonIsotrivial k F' →
  ∀ φ : PiG k A l F₀ →* PiG k A' l F₀', OvG A A' l φ → OpG A A' l φ →
  ∀ (e e' : ℕ) (ψ ψ' : TT k A' F' l →+* TT k A F l), IsSemilinearIntertwiner A A' p l e ψ φ → IsSemilinearIntertwiner A A' p l e' ψ' φ →
    ∀ y, ψ y ^ p ^ e' = ψ' y ^ p ^ e

def CurveMapGivesOpenMap : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F') (A A' : Type) [Field A] [Algebra F A]
    [Field A'] [Algebra F' A'],
    PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l → ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' →
  ∀ (e : ℕ) (ψ₀ : F' →+* F), (∀ c : k, ψ₀ (algebraMap k F' c) = algebraMap k F c ^ p ^ e) →
    (∀ (d : k ≃ₐ[K] k) (s : ConstantPreservingAut₃ k F) (s' : ConstantPreservingAut₃ k F'), ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀ d s → ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀' d s' →
      ∀ x : F', s.σ (ψ₀ x) = ψ₀ (s'.σ x)) →
  ∃ (ψ : TT k A' F' l →+* TT k A F l) (φ : PiG k A l F₀ →* PiG k A' l F₀'),
    (∀ x : F', ψ (aT k A' l x) = aT k A l (ψ₀ x)) ∧ OvG A A' l φ ∧ OpG A A' l φ ∧ IsSemilinearIntertwiner A A' p l e ψ φ

def NonIsotrivialCurveStatement₂ : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F') (A A' : Type) [Field A] [Algebra F A]
    [Field A'] [Algebra F' A'],
    PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l → ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' →
  ∀ (e : ℕ) (ψ : TT k A' F' l →+* TT k A F l) (φ : PiG k A l F₀ →* PiG k A' l F₀'), IsSemilinearIntertwiner A A' p l e ψ φ →
  ∃ ψ₀ : F' →+* F, (∀ x : F', ψ (aT k A' l x) = aT k A l (ψ₀ x)) ∧
    ∀ (d : k ≃ₐ[K] k) (s : ConstantPreservingAut₃ k F) (s' : ConstantPreservingAut₃ k F'), ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀ d s → ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀' d s' →
      ∀ x : F', s.σ (ψ₀ x) = ψ₀ (s'.σ x)

def LiftsDifferByAutomorphism : Prop :=
  ∀ (l : ℕ) (k F F' A A' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Field A]
    [Algebra F A] [Field A'] [Algebra F' A'], PadicSections.G.twBase k F' A' l →
  ∀ ψ ψ' : TT k A' F' l →+* TT k A F l, (∀ x : F', ψ (aT k A' l x) = ψ' (aT k A' l x)) →
    ∃ δ : RingAut (TT k A' F' l), (∀ x : F', δ (aT k A' l x) = aT k A' l x) ∧ ∀ y, ψ' y = ψ (δ y)


def MoS (k F : Type) [Field k] [Field F] [Algebra k F] (S : Set (HPlace k F)) : Prop :=
  ∀ J : Finset F, Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) = ⊤ →
    (∀ V ∈ S, ∃ x ∈ Subfield.closure (J : Set F), x ∉ V.1) →
    ∃ x ∈ J, ∃ y ∈ J, AlgebraicIndependent (⊥ : Subfield F) ![x, y]

def KpS (K : Type) [Field K] {k F : Type} [Field k] [Field F] [Algebra K k] [Algebra k F]
    (F₀ : Subfield F) (S : Set (HPlace k F)) : Prop :=
  ∀ (d : k ≃ₐ[K] k) (s : ConstantPreservingAut₃ k F), ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀ d s → ∀ V ∈ S, HPlace.push s V ∈ S

section G

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]

variable (k A) in
abbrev FunctionFieldTower₃ (F : Type) [Field F] [Algebra k F] [Algebra F A] (l : ℕ) (S : Set (HPlace k F)) : Type :=
  ↥(PadicSections.G.twT k F A l S)

variable (k A) in
def aS (l : ℕ) (S : Set (HPlace k F)) (x : F) : FunctionFieldTower₃ k A F l S := algebraMap F (FunctionFieldTower₃ k A F l S) x

variable (A) in
def cS (l : ℕ) (S : Set (HPlace k F)) (c : k) : FunctionFieldTower₃ k A F l S := aS k A l S (algebraMap k F c)

variable (k A) in
def PiS (l : ℕ) (S : Set (HPlace k F)) (F₀ : Subfield F) : Subgroup (RingAut (FunctionFieldTower₃ k A F l S)) :=
  ⨅ x ∈ F₀, MulAction.stabilizer (RingAut (FunctionFieldTower₃ k A F l S)) (aS k A l S x)

end G

section H

variable {k F A F' A' : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]
  [Field F'] [Algebra k F'] [Field A'] [Algebra F' A']

variable (A A') in
def OvS (l : ℕ) {S : Set (HPlace k F)} {S' : Set (HPlace k F')} {F₀ : Subfield F} {F₀' : Subfield F'} (φ : PiS k A l S F₀ →* PiS k A' l S' F₀') : Prop :=
  (∀ (g : PiS k A l S F₀) (c c' : k), (g : RingAut (FunctionFieldTower₃ k A F l S)) (cS A l S c) = cS A l S c' →
      (φ g : RingAut (FunctionFieldTower₃ k A' F' l S')) (cS A' l S' c) = cS A' l S' c') ∧
    ∀ y : FunctionFieldTower₃ k A' F' l S', ∃ J : Finset (FunctionFieldTower₃ k A F l S), ∀ g : PiS k A l S F₀,
      (∀ x ∈ J, (g : RingAut (FunctionFieldTower₃ k A F l S)) x = x) → (φ g : RingAut (FunctionFieldTower₃ k A' F' l S')) y = y

variable (A A') in
def OpS (l : ℕ) {S : Set (HPlace k F)} {S' : Set (HPlace k F')} {F₀ : Subfield F} {F₀' : Subfield F'} (φ : PiS k A l S F₀ →* PiS k A' l S' F₀') : Prop :=
  ∃ J : Finset (FunctionFieldTower₃ k A' F' l S'), ∀ σ : PiS k A' l S' F₀',
    (∀ x : F', (σ : RingAut (FunctionFieldTower₃ k A' F' l S')) (aS k A' l S' x) = aS k A' l S' x) →
    (∀ y ∈ J, (σ : RingAut (FunctionFieldTower₃ k A' F' l S')) y = y) →
    ∃ g : PiS k A l S F₀, (∀ x : F, (g : RingAut (FunctionFieldTower₃ k A F l S)) (aS k A l S x) = aS k A l S x) ∧ φ g = σ

end H

def SemilinearIntertwinerStatement : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F') (A A' : Type) [Field A] [Algebra F A]
    [Field A'] [Algebra F' A'] (S : Set (HPlace k F)) (S' : Set (HPlace k F')), l ≠ p →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l →
    ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' → KpS K F₀ S → KpS K F₀' S' → 
    (∃ S'' ⊆ S', PadicSections.G.twHypS S'' ∧ MoS k F' S'') →
  ∀ φ : PiS k A l S F₀ →* PiS k A' l S' F₀', OvS A A' l φ → OpS A A' l φ →
  ∃ (e : ℕ) (ψ : FunctionFieldTower₃ k A' F' l S' →+* FunctionFieldTower₃ k A F l S), (∀ c : k, ψ (cS A' l S' c) = cS A l S c ^ p ^ e) ∧
    ∀ (g : PiS k A l S F₀) (y : FunctionFieldTower₃ k A' F' l S'),
      (g : RingAut (FunctionFieldTower₃ k A F l S)) (ψ y) = ψ ((φ g : RingAut (FunctionFieldTower₃ k A' F' l S')) y)


end PadicSections.G.Mv
