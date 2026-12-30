import Gln.GaussianModel.FiniteCovers.Probes.Defs

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Real
open Integers (placesOver PrimePlace)

def weight (S : Finset Nat.Primes) : ℝ := ∑ q ∈ S, log q / q

theorem finite_window (ξ r : ℝ) : {q : Nat.Primes | q.1 % 4 = 1 ∧ |log q - ξ| < r}.Finite :=
  ((finite_Iic ⌊exp (ξ + r)⌋₊).preimage Subtype.val_injective.injOn).subset fun q h =>
    Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.2 q.2.pos)).1 (by linarith [(abs_lt.1 h.2).2]))

def window (ξ : ℝ) : Finset Nat.Primes := (finite_window ξ (1 / 50)).toFinset

@[simp] theorem mem_window {ξ q} : q ∈ window ξ ↔ q.1 % 4 = 1 ∧ |log q - ξ| < 1 / 50 := by simp [window]

theorem of_mem_window {ξ q} (h : q ∈ window ξ) : q.1 % 4 = 1 ∧ |log q - ξ| ≤ 1 := (mem_window.1 h).imp id fun _ => by linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) (S : Finset Nat.Primes) (Δ ε : ℝ)

def MeanLE (f : PrimePlace L → ℝ) : Prop := ∃ δ : Nat.Primes → L.Place → ℝ, (∀ q ∈ S, Integrable (δ q) (placesOver P.D q)) ∧
  (∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, f (q, v) ≤ δ q v) ∧ ∑ q ∈ S, log q / q * ∫ v, δ q v ∂placesOver P.D q ≤ ε * weight S

def order (ω : PrimePlace L) : ℝ := Δ * (log ω.1 / ω.1) * P.D.ord ω.1 ω.2

structure Fits (A : L.SubspaceFlag) (F : PrimePlace L → L.SubspaceFlag) : Prop where
  nonempty : S.Nonempty
  pos : 0 < Δ
  rat : A.In (P.Rat ·)
  inW : A.In P.IsSubspaceOfW
  neutral (ω) : (F ω).In (Neutral ·)
  height : A.height ≤ .ofReal (ε * Δ * weight S)
  near : MeanLE P S ε fun ω => flagDist ω.2 (order P Δ ω) A (F ω)

end FiniteCoverTheory.Generic
