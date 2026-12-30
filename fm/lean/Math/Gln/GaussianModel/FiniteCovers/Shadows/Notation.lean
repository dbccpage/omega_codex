import Gln.GaussianModel.FiniteCovers.Defs
import Gln.GaussianModel.LanglandsGroup.IntermediateStatements
import Gln.GaussianModel.LanglandsGroup.Lattice.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Defs
import Gln.GaussianModel.Foundations.Places.Basic

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places MeasureTheory Set
variable {L : Lin} [World L] {Z : Flow} {ι : Type} [Finite ι]

structure Closure (Ω : SubField L) : Prop where
  const : (Neutral : Class L) ≤ Ω.toClass
  closed : IsClosure Ω Ω
  steps : LanglandsGroupTheory.StepsIn Ω Ω
  dense {ι : Type} [Finite ι] {X : L.Sub ι} {ε : ℝ} : Ω X → 0 < ε → ∃ Y, Ω Y ∧ Bdl Y ∧ dist X Y < ε

def shade (Ω : SubField L) (A : L.SubspaceFlag) : L.SubspaceFlag := Nullstellensatz.shadowOf (Ω ·) A.meanOn

variable [Sheaves L] [Places L]

def weight (J : L.Div) : Measure L.Place := volume.withDensity fun v => .ofReal (order J v)

instance (J : L.Div) : IsFiniteMeasure (weight J) := isFiniteMeasure_withDensity_ofReal (integrable_order J).2

variable (L Z) in
structure Probe where
  J : L.Div
  nonneg : 0 ≤ J
  ζ : L.Place → Z
  measurable : Measurable ζ
  part {U} : MeasurableSet U → ∃ V : L.Div, 0 ≤ V ∧ order V =ᵐ[volume] (ζ ⁻¹' U).indicator (order J)
  fine {ε : ℝ} : 0 < ε → ∃ (n : ℕ) (f : Z → Fin n), Measurable f ∧ ∀ k, (weight J).real {v | f (ζ v) = k} ≤ ε

namespace Probe
variable (P : Probe L Z) (Ω : SubField L)

abbrev μ : Measure L.Place := weight P.J

def Galois (f : L.Place → ℝ) : Prop := ∃ g : Z → ℝ, Measurable g ∧ ∀ᵐ v ∂P.μ, f v = g (P.ζ v)

structure IsDiv (V : L.Div) : Prop where
  nonneg : 0 ≤ V
  out : ∃ (g : Z → ℝ) (C : ℝ), Measurable g ∧ (∀ z, g z ∈ Icc 0 C) ∧ ∀ᵐ v, order V v = g (P.ζ v) * order P.J v

def sheaves : Class (Core.lin L) :=
  sInf {Q | (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Ω X → Q (sheaf X)) ∧ ∀ V, P.IsDiv V → Q (ideal V)}

def len (x : ℝ) (F : L.Sheaf ι) (v : L.Place) : ℝ := lenTo F v (x * order P.J v) / order P.J v

def layerCorank (s t : ℝ) (F : L.Sheaf ι) (v : L.Place) : ℝ := Nat.card ι - (P.len (s + t) F v - P.len s F v) / t

structure Over : Prop where
  div {V} : P.IsDiv V → LanglandsGroupTheory.DivOver Ω V
  galois {ι : Type} [Finite ι] {F : L.Sheaf ι} {x : ℝ} : P.sheaves Ω F → 0 < x → P.Galois (P.len x F)

end Probe
end FiniteCoverTheory.Shadows
