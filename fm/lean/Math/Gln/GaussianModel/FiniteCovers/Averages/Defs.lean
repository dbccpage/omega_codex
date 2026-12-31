import Gln.GaussianModel.FiniteCovers.Averages.VariationalPrinciple

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Real Set

variable {L : Lin} [World L] {Z Z' : Flow} {ι : Type}

structure Loads (Z : Flow) (ι : Type) where
  index : Finset ι
  κ : ι → Z → ℝ
  price : ℝ
  confined (i) : Confined (κ i)
  nonneg (i ζ) : 0 ≤ κ i ζ
  price_pos : 0 < price
  leStrengthBoundPrice (ζ) : ∑ i ∈ index, κ i ζ ≤ price

namespace Loads
variable (W : Loads Z ι)

attribute [fun_prop] confined
@[fun_prop] theorem bddReal (i) : BddReal (W.κ i) := (W.confined i).1
@[fun_prop] theorem measurable (i) : Measurable (W.κ i) := (W.confined i).measurable

theorem κ_le {i} (h : i ∈ W.index) (ζ) : W.κ i ζ ≤ W.price := (Finset.single_le_sum (fun i _ => W.nonneg i ζ) h).trans (W.leStrengthBoundPrice ζ)

@[simps] def translate (u : Z) : Loads Z ι :=
  ⟨W.index, fun i ζ => W.κ i (ζ * u), W.price, fun i => ⟨by fun_prop, (W.confined i).support.elim fun ξ h =>
    ⟨ξ + |Z.pos u|, fun ζ n => by have := h _ n; rw [Z.pos_mul] at this; grind⟩⟩, fun _ _ => W.nonneg .., W.price_pos, fun _ => W.leStrengthBoundPrice _⟩

end Loads

structure ConstantMarks (B : ℝ) (m : ι → Z → L.SubspaceFlag) : Prop where
  measurable (i) : SqMeasurable (m i)
  neutral (i ζ) : (m i ζ).In (Neutral ·)
  mean_eq (i ζ) : (m i ζ).mean = 0
  moment (i ζ) : (m i ζ).MomentLE B

theorem ConstantMarks.bddFlags {B} {m : ι → Z → L.SubspaceFlag} (h : ConstantMarks B m) (i) : BddFlags (m i) :=
  ⟨h.measurable i, _, fun ζ => le_sqrt_of_sq_le (Averages.sq_norm_le (h.moment i ζ))⟩

structure Loads.Fine (W : Loads Z ι) (q : Onto Z Z') (j : ℕ) (m : ι → Z → L.SubspaceFlag) : Prop extends ConstantMarks j m where
  card : W.index.card ≤ j
  price : W.price ∈ Icc (1 : ℝ) j
  support {i ζ} : i ∈ W.index → W.κ i ζ ≠ 0 → |Z.pos ζ| ≤ log j
  steady : ∃ e : Z → ℝ, Integrable e ∧ ∫ ζ, e ζ ≤ exp (-2 * √j) ∧ ∀ i ∈ W.index, ∀ ζ u, dist (q u) 1 ≤ exp (-j) →
    |W.κ i (ζ * u) - W.κ i ζ| + W.κ i ζ * d2 (m i (ζ * u)) (m i ζ) ≤ e ζ

end FiniteCoverTheory

namespace GaussianFoundations.SlidingFunctions.Frobenius
open FiniteCoverTheory GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Filter Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : Type} (T : Frobenius D Z) (W : Loads Z ι)

def burden (z : Z) : ℝ := ∑ i ∈ W.index, T.total (W.κ i) z

def weigh (z : Z) (f : ι → Z → ℝ) : ℝ := ∑ i ∈ W.index, T.total (fun ζ => W.κ i ζ * f i ζ) z

def respond (κ : Z → ℝ) (m : Z → L.SubspaceFlag) (t : ℝ) (z : Z) (y : L.SubspaceFlag) : ℝ :=
  ∫ ω, κ (T.θ ω * z⁻¹) * response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m (T.θ ω * z⁻¹)) y ∂weights D

def gain (m : ι → Z → L.SubspaceFlag) (t : ℝ) (z : Z) (y : L.SubspaceFlag) : ℝ :=
  ∑ i ∈ W.index, T.respond (W.κ i) (m i) t z y - W.price * y.height.toReal / exp (Z.pos z - t)

@[irreducible] def mixed (m : ι → Z → L.SubspaceFlag) (t : ℝ) (z : Z) : L.SubspaceFlag := Classical.epsilon (IsAverage (T.gain W m t z))

def remoteBandCoherence (m : ι → Z → L.SubspaceFlag) : ℝ := limUnder atTop fun ξ => ∫ z in unitBand Z ξ, ‖T.mixed W m 0 z‖ ^ 2

end GaussianFoundations.SlidingFunctions.Frobenius
