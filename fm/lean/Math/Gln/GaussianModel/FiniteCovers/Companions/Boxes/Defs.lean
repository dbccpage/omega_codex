import Gln.GaussianModel.FiniteCovers.Companions.Defs
import Gln.GaussianModel.FiniteCovers.Rigidity.Markings
import Gln.GaussianModel.FiniteCovers.Rigidity.Frames
import Gln.GaussianModel.FiniteCovers.Averages.MixedMarkingLaws
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Gates
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Congruence

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Matrix MeasureTheory
open Integers (HoldsForMostPlaces window)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) (ℓ : ℕ) [Fact ℓ.Prime]

structure Box where
  R : Digits L ℓ
  c : Entropy.Leads R
  M : Rigid.Frame Z
  x : Fin M.D → ℝ
  E : Subfield ℝ
  (r a s : ℕ)
  weil : IsWeilFunction T E r a (M.val x)
  β_eq : M.β = a / 2
  injective : Function.Injective M.val
  basis (l) : ∃ g, M.ρ g *ᵥ x = Pi.single l 1
  act : GalQ →ₜ* Matrix (Fin s) (Fin s) ℤ_[ℓ]
  (form y : Fin s → ℤ_[ℓ])
  basis' (i) : ∃ σ, act σ *ᵥ y = Pi.single i 1
  faithful (w) : (∀ σ, form ⬝ᵥ act σ *ᵥ w = 0) → w = 0
  φ : ℝ →+ ℚ
  int {g} : g ∈ E → IsIntegral ℤ g → ∃ b : ℤ, φ g = b
  near : ∀ ε > 0, HoldsForMostPlaces D fun ω => ‖((form ⬝ᵥ act (T.galois (T.θ ω)) *ᵥ y : ℤ_[ℓ]) : ℚ_[ℓ]) - φ (M.val x (T.θ ω))‖ ≤ ε

def defect (Y : Z → L.SubspaceFlag) (h ξ P : ℝ) : ℝ :=
  ∫ z in unitBand Z ξ, ∫ ω, rampDist ω.2 (D.thick h (Z.pos z) ω) (Y z) (Y (z * T.θ ω)) ∂window D 1 P

variable (Z) in
@[simps] def unitLoads (price : ℝ) : Loads Z Unit where
  index := {()}
  κ _ := (unitBand Z 0).indicator fun _ => 1
  price := max 1 price
  confined _ := ⟨(BddReal.const 1).indicator (band_measurableSet ..), 1, fun ζ h =>
    have m := Set.mem_of_indicator_ne_zero h; abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩⟩
  nonneg _ := Set.indicator_nonneg (by simp)
  price_pos := by positivity
  leStrengthBoundPrice ζ := by by_cases h : ζ ∈ unitBand Z 0 <;> simp [h]

namespace Box
variable {T ℓ} (B : Box T ℓ) (price : ℝ) (N k n : ℕ)

def val (w : Fin B.s → ℤ_[ℓ]) (σ : GalQ) : ℤ_[ℓ] := B.form ⬝ᵥ B.act σ *ᵥ w

abbrev level : Subgroup GalQ := Arithmetic.level B.act k

def adic : Register ℕ (Fin ℓ) (Fin B.s → ZMod (ℓ ^ k)) :=
  (exists_register (ℓ := ℓ) (m := k * B.s) (Fin B.s → ZMod (ℓ ^ k)) (by simp [pow_mul]) (∅ : Finset ℕ)).choose

def pushControl : Register ℕ (Fin ℓ) (ZMod (ℓ ^ k)) := (exists_register (ℓ := ℓ) (m := k) (ZMod (ℓ ^ k)) (by simp) (B.adic k).digits).choose

theorem disjoint_digits_adic_digits : Disjoint (B.pushControl k).digits (B.adic k).digits :=
  (exists_register (ℓ := ℓ) (m := k) (ZMod (ℓ ^ k)) (by simp) (B.adic k).digits).choose_spec

def shift (τ : UnitAddCircle) (_ : Unit) (ζ : Z) (u : Controls ℓ) : UnitAddCircle :=
  (residue k (B.form ᵥ* B.act (T.galois ζ)) ⬝ᵥ (B.adic k).read u).toAddCircle + ((B.pushControl k).read u).val • τ

def shifted (τ : UnitAddCircle) : Unit → Z → L.SubspaceFlag := B.M.marks B.c (fun _ => 1) N n (B.shift k τ)

abbrev marks : Unit → Z → L.SubspaceFlag := B.shifted N k n 0

def Y (z : Z) : L.SubspaceFlag := T.mixed (unitLoads Z price) (B.marks N k n) 0 z

def coh : ℝ := T.remoteBandCoherence (unitLoads Z price) (B.marks N k n)

abbrev Vec := (Fin B.M.D → ℤ) × (Fin B.s → ℤ_[ℓ])

def gate (v : B.Vec) : Gate SlidingFunctions.Digit (Fin ℓ) :=
  Rigid.push B.M.D n (fun x => ((B.pushControl k).read (x ∘ .inr)).val • v.1) * control ((B.adic k).move fun u => (B.pushControl k).read u • residue k v.2)

def autOfVec (v : B.Vec) : Aut L := B.R.gate (B.gate k n v)

def multiplier : ℝ := haveI := B.weil.field
  ((Rigid.exists_represent B.E).choose_spec (2 + Real.exp (n ^ (3 / 4 : ℝ))) (le_add_of_nonneg_right (Real.exp_nonneg _))
    (.mk' (fun g => (B.φ g / ℓ ^ k : ℝ)) fun _ _ => by simp [add_div]) 0).choose

def vector (z : Z) : B.Vec := (fun l => round (ℓ ^ n * B.multiplier k n * (B.M.ρ z *ᵥ B.x) l), -(B.act (T.galois z) *ᵥ B.y))

end Box
end FiniteCoverTheory.FrobeniusIntegralMatrices
