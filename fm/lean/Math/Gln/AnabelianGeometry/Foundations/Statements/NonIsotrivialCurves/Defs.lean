import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

def IsNonIsotrivial (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ J : Finset F, Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) = ⊤ →
    ∃ x ∈ J, ∃ y ∈ J, AlgebraicIndependent (⊥ : Subfield F) ![x, y]

section G

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]

variable (k A) in
abbrev TT (F : Type) [Field F] [Algebra k F] [Algebra F A] (l : ℕ) : Type := ↥(PadicSections.G.twT k F A l ∅)

variable (k A) in
def aT (l : ℕ) (x : F) : TT k A F l := algebraMap F (TT k A F l) x

variable (A) in
def cT (l : ℕ) (c : k) : TT k A F l := aT k A l (algebraMap k F c)

variable (k A) in
def PiG (l : ℕ) (F₀ : Subfield F) : Subgroup (RingAut (TT k A F l)) :=
  ⨅ x ∈ F₀, MulAction.stabilizer (RingAut (TT k A F l)) (aT k A l x)

end G

section H

variable {k F A F' A' : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A]
  [Field F'] [Algebra k F'] [Field A'] [Algebra F' A']

variable (A A') in
def OvG (l : ℕ) {F₀ : Subfield F} {F₀' : Subfield F'} (φ : PiG k A l F₀ →* PiG k A' l F₀') : Prop :=
  (∀ (g : PiG k A l F₀) (c c' : k), (g : RingAut (TT k A F l)) (cT A l c) = cT A l c' →
      (φ g : RingAut (TT k A' F' l)) (cT A' l c) = cT A' l c') ∧
    ∀ y : TT k A' F' l, ∃ J : Finset (TT k A F l), ∀ g : PiG k A l F₀,
      (∀ x ∈ J, (g : RingAut (TT k A F l)) x = x) → (φ g : RingAut (TT k A' F' l)) y = y

variable (A A') in
def OpG (l : ℕ) {F₀ : Subfield F} {F₀' : Subfield F'} (φ : PiG k A l F₀ →* PiG k A' l F₀') : Prop :=
  ∃ J : Finset (TT k A' F' l), ∀ σ : PiG k A' l F₀',
    (∀ x : F', (σ : RingAut (TT k A' F' l)) (aT k A' l x) = aT k A' l x) →
    (∀ y ∈ J, (σ : RingAut (TT k A' F' l)) y = y) →
    ∃ g : PiG k A l F₀, (∀ x : F, (g : RingAut (TT k A F l)) (aT k A l x) = aT k A l x) ∧ φ g = σ

end H

def NonIsotrivialCurveStatement : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F') (A A' : Type) [Field A] [Algebra F A]
    [Field A'] [Algebra F' A'] (g' : ℕ), l ≠ p →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l →
    ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' → IsGenus k F' g' → 2 ≤ g' → IsNonIsotrivial k F' →
  ∀ φ : PiG k A l F₀ →* PiG k A' l F₀', OvG A A' l φ → OpG A A' l φ →
  ∃ (e : ℕ) (ψ : TT k A' F' l →+* TT k A F l), (∀ c : k, ψ (cT A' l c) = cT A l c ^ p ^ e) ∧
    ∀ (g : PiG k A l F₀) (y : TT k A' F' l),
      (g : RingAut (TT k A F l)) (ψ y) = ψ ((φ g : RingAut (TT k A' F' l)) y)

end PadicSections.G.Mv
