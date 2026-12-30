import Gln.GaussianModel.MaassForms.Curve.Divisor
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

namespace Grand.Twisted
open Maass MeasureTheory Filter Topology Function ComplexConjugate

variable {G : HaarGroup}

variable (G) in
structure PhaseProfile where
  toFun : G → Circle → ℝ
  nonneg' (u z) : 0 ≤ toFun u z
  continuous' : Continuous fun p : G × Circle => toFun p.1 p.2
  bounded' : ∃ B : Profile G, ∀ u z, toFun u z ≤ B u

scoped instance instMeasurableSpaceCircle_gaussianModel : MeasurableSpace Circle := borel _
scoped instance instBorelSpaceCircle : BorelSpace Circle := ⟨rfl⟩

def phases : Measure Circle := .haarMeasure ⊤

instance : IsProbabilityMeasure phases := ⟨Measure.haarMeasure_self⟩
instance : phases.IsHaarMeasure := by unfold phases; infer_instance

namespace PhaseProfile

instance : FunLike (PhaseProfile G) G (Circle → ℝ) := ⟨toFun, by rintro ⟨⟩ ⟨⟩ h; congr⟩

@[ext] theorem ext {χ χ' : PhaseProfile G} (h : ∀ u z, χ u z = χ' u z) : χ = χ' := DFunLike.ext _ _ fun u => funext (h u)

@[simp] theorem coe_mk (f a b c) : ⇑(⟨f, a, b, c⟩ : PhaseProfile G) = f := rfl

@[simp] theorem nonneg (χ : PhaseProfile G) (u z) : 0 ≤ χ u z := χ.nonneg' u z

theorem bounded (χ : PhaseProfile G) : ∃ B : Profile G, ∀ u z, χ u z ≤ B u := χ.bounded'

@[fun_prop] theorem continuous (χ : PhaseProfile G) {X : Type*} [TopologicalSpace X] {f : X → G} {g : X → Circle} (a : Continuous f) (b : Continuous g) :
    Continuous fun x => χ (f x) (g x) := χ.continuous'.comp (a.prodMk b)

def flat (ψ : Profile G) : PhaseProfile G := ⟨fun u _ => ψ u, by simp, ψ.continuous.fst', ψ, by simp⟩

def turn (χ : PhaseProfile G) (θ : Circle) : PhaseProfile G := ⟨fun u z => χ u (z * θ), by simp, by fun_prop, χ.bounded.imp fun _ h _ _ => h _ _⟩

instance : SMul ℝ (PhaseProfile G) := ⟨fun t χ => ⟨fun u z => max t 0 * χ u z, fun u z => mul_nonneg (by simp) (by simp), by fun_prop,
  χ.bounded.elim fun B h => ⟨t • B, fun u z => mul_le_mul_of_nonneg_left (h u z) (by simp)⟩⟩⟩

def ripple (ψ : Profile G) (κ : C(G, ℂ)) (h : ∀ u, ‖κ u‖ ≤ ψ u) : PhaseProfile G :=
  have b (u) (z : Circle) := abs_le.1 ((Complex.abs_re_le_norm (κ u * conj (z : ℂ))).trans (show _ ≤ ψ u by simpa using h u))
  ⟨fun u z => ψ u + (κ u * conj (z : ℂ)).re, fun u z => by linarith [b u z], by have := ψ.continuous; fun_prop, ψ + ψ,
    fun u z => by rw [Divisor.add_apply]; linarith [b u z]⟩

@[simp] theorem flat_apply (ψ : Profile G) (u z) : flat ψ u z = ψ u := rfl
@[simp] theorem turn_apply (χ : PhaseProfile G) (θ u z) : χ.turn θ u z = χ u (z * θ) := rfl
@[simp] theorem smul_apply (t : ℝ) (χ : PhaseProfile G) (u z) : (t • χ) u z = max t 0 * χ u z := rfl
theorem ripple_apply (ψ : Profile G) (κ h u z) : ripple ψ κ h u z = ψ u + (κ u * conj (z : ℂ)).re := rfl

def mass (χ : PhaseProfile G) : ℝ := ∫ u, ∫ z, χ u z ∂phases

end PhaseProfile

variable (G) in
class Waves where
  wave : G → G → Circle
  comm (u v : G) : u * v = v * u
  continuousCircleCharacter (ξ) : Continuous (wave ξ)
  circleCharacterMul (ξ u v) : wave ξ (u * v) = wave ξ u * wave ξ v
  mul_character₂ (ξ η u) : wave (ξ * η) u = wave ξ u * wave η u
  tendsto (χ : PhaseProfile G) : Tendsto (fun ξ => ∫ u, χ u (wave ξ u)) (cocompact G) (𝓝 χ.mass)

export Waves (wave continuousCircleCharacter circleCharacterMul mul_character₂)
attribute [fun_prop] continuousCircleCharacter

def PhaseProfile.profileAtFrequency [Waves G] (χ : PhaseProfile G) (ξ : G) : Profile G := .ofFun (fun u => χ u (wave ξ u)) (by simp) (by fun_prop)
  (χ.bounded.elim fun B h => B.hasCompactSupport.mono fun u n z => n (le_antisymm (z ▸ h u _) (by simp)))

@[simp] theorem PhaseProfile.frequency_apply [Waves G] (χ : PhaseProfile G) (ξ u) : χ.profileAtFrequency ξ u = χ u (wave ξ u) := rfl

def hat [Waves G] (κ : G → ℂ) (ξ : G) : ℂ := ∫ u, κ u * conj (wave ξ u : ℂ)

variable (G) in
structure Quad where
  (ψ β : Profile G)
  (κ ν : C(G, ℂ))
  norm_κ (u) : ‖κ u‖ ≤ ψ u
  norm_ν (u) : ‖ν u‖ ≤ β u
  disjoint : Disjoint ψ β
  ψ_pos : 0 < ψ.mass
  β_pos : 0 < β.mass

namespace Quad
variable (q : Quad G)

def zeros : PhaseProfile G := .ripple q.ψ q.κ q.norm_κ
def cell : PhaseProfile G := .ripple q.β q.ν q.norm_ν
def width : ℝ := q.ψ.mass + q.β.mass

end Quad
end Grand.Twisted
