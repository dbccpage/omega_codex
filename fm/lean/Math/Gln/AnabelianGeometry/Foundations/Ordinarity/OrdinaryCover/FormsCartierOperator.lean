import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

noncomputable abbrev dd (f : F) : KaehlerDifferential k F := KaehlerDifferential.D k F f

def FormIn (E : HDiv k F) (ω : KaehlerDifferential k F) : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t →
    ∃ h : F, ω = h • dd (k := k) t ∧ V.1.valuation h ≤ V.1.valuation t ^ (-(E V))

variable (k F) in
def BoundedPoleForms (E : HDiv k F) : Submodule k (KaehlerDifferential k F) :=
  Submodule.span k {ω | FormIn E ω}

structure IsCartier (q : ℕ) (C : KaehlerDifferential k F →+ KaehlerDifferential k F) : Prop where
  semi : ∀ (f : F) (ω : KaehlerDifferential k F), C (f ^ q • ω) = f • C ω
  exact : ∀ f : F, C (dd (k := k) f) = 0
  log : ∀ f : F, C (f ^ (q - 1) • dd (k := k) f) = dd (k := k) f

def IsSer (V : HPlace k F) (t f : F) (a : ℕ → k) : Prop :=
  ∀ n : ℕ, V.1.valuation (f - ∑ i ∈ Finset.range n, algebraMap k F (a i) * t ^ i) ≤
    V.1.valuation t ^ n

def IsFormSer (V : HPlace k F) (t : F) (ω : KaehlerDifferential k F) (a : ℕ → k) : Prop :=
  ∃ h : F, ω = h • dd (k := k) t ∧ IsSer V t h a

noncomputable def dlog (f : F) : KaehlerDifferential k F := f⁻¹ • dd (k := k) f

structure CycCov (l : ℕ) (E : Type u) [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] where
  y : E
  f : F
  D : HDiv k F
  pow : y ^ l = algebraMap F E f
  div : IsDivOf k F f (l • D)
  gen : Algebra.adjoin F {y} = ⊤
  deg : Module.finrank F E = l

noncomputable def pull (E : Type u) [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] :
    KaehlerDifferential k F →ₗ[F] KaehlerDifferential k E :=
  KaehlerDifferential.map k k F E

def CycCov.new {l : ℕ} {E : Type u} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (c : CycCov (k := k) (F := F) l E) : Submodule k (KaehlerDifferential k E) :=
  Submodule.span k {ω | ∃ j : ℕ, 0 < j ∧ j < l ∧ ∃ η, FormIn ((j : ℤ) • c.D) η ∧
    ω = c.y ^ j • pull E η}

end

end O
end PadicSections
