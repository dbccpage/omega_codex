import Gln.GaussianModel.FormsAsCovers.Cover.Defs
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.HeightScalingEmbedding
import Gln.GaussianModel.Foundations.Motives.Crossings.LocalBounds

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Rules Filter MeasureTheory Grand FormsAsCovers.Powers FormsAsCovers.Powers.Bands

section
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} (c : GaussianFoundations.Curve L Z)

abbrev Carries (z : Z) (J J' : L.Place → ℝ) : Prop := Graph.Base.Moves ((c.tr z).restrict (inf_le_left (b := Bdl))) J J'

def Triple.deg₁ (D : Triple L Z) : ℝ := mass D.1 + ∫ v, D.2.1 v

def Triple.deg₂ (D : Triple L Z) : ℝ := comass D.1 + ∫ v, D.2.2 v

variable {c} in
def _root_.FormsAsCovers.Powers.Bands.Eqn.formula (e : Eqn c) : Formula c (Unit ⊕ Unit) :=
  .relComp (.left e.Ψ (c.alg_of_const e.const.2) (c.C.bundle_of_constant e.const.2)) <| .relComp
    (.comap (.fst - .snd) (.sup (.left (e.K₁.pow _) (Class.pow _ e.mem₁.1) (Class.pow _ e.mem₁.2)) (.right (e.K₂.pow _) (Class.pow _ e.mem₂.1) (Class.pow _ e.mem₂.2))))
    (.comap (.pair .snd .fst) (.left e.Φ (c.alg_of_const e.const.1) (c.C.bundle_of_constant e.const.1)))

end

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')

variable (N) in
def flowAt (t : ℝ) : Z := (exists_central N t).choose

def Stable (J : L'.Place → ℝ) : Prop := ∀ (t : ℝ) ⦃s : ℝ⦄, 0 ≤ s → Carries R.curve (flowAt N t) (s • J) ((Real.exp t * s) • J)

structure Effective (D : Triple L' Z) : Prop where
  band : IsTheta R.curve.square D.1
  first : Stable R D.2.1
  second : Stable R D.2.2

def triples : Submodule ℝ (Triple L' Z) := .span ℝ {D | Effective R D}

structure Admissible (D : Triple L' Z) : Prop where
  mem : D ∈ triples R
  deg₁ : D.deg₁ = 0
  deg₂ : D.deg₂ = 0

structure Pencil where
  (zero pole : L'.Place → ℝ)
  stable_zero : Stable R zero
  stable_pole : Stable R pole
  deg_zero : ∫ v, zero v = 1
  deg_pole : ∫ v, pole v = 1
  apart : ∀ᵐ v, zero v = 0 ∨ pole v = 0

namespace Pencil
variable {R} (𝓧 : Pencil R) {P : Type*} (o : Triple L' Z →ₗ[ℝ] P → ℝ)

abbrev div : L'.Place → ℝ := 𝓧.zero - 𝓧.pole

def cut (D : Triple L' Z) : Triple L' Z := D - (0, D.deg₁ • 𝓧.pole, D.deg₂ • 𝓧.pole)

def IsFinite (p : P) : Prop := 0 ≤ o (0, 𝓧.div, 0) p ∧ 0 ≤ o (0, 0, 𝓧.div) p

abbrev ord (D : Triple L' Z) : P → ℝ := o (𝓧.cut D)

structure HasEquationOf (𝔼 : Submodule ℝ (Triple L' Z)) (D : Triple L' Z) : Prop where
  triple : D ∈ triples R
  mem : 𝓧.cut D ∈ 𝔼

structure Obeys (l : Filter P) (𝔼 : Submodule ℝ (Triple L' Z)) (o : Triple L' Z →ₗ[ℝ] P → ℝ) : Prop extends Orders R.curve l 𝔼 o where
  rich : (consts R.curve).Rich
  first : (0, 𝓧.div, 0) ∈ 𝔼
  second : (0, 0, 𝓧.div) ∈ 𝔼

end Pencil

structure IsCrossings (B : L'.Place → ℝ) : Prop where
  stable : Stable R B
  le {ψ : Z → ℝ} : Zeros.Within {1}ᶜ ψ → ∃ k ≥ (0 : ℝ), ∀ᵐ v, MeasureTheory.integral (R.curve.κ v) ψ ≤ k * B v

end FormsAsCovers.Cover
