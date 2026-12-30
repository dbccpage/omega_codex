import Gln.GaussianModel.FiniteCovers.Converse.MatrixCoefficients
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Notation

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy

variable {s N : ℕ} {α : Type*}

def bits (lo hi : ℕ) (x : ZMod (2 ^ N)) : ℕ := x.val % 2 ^ hi / 2 ^ lo

theorem lead_eq_bits (h : ℕ) (x : ZMod (2 ^ N)) : lead h x = bits (N - h) N x := by rw [bits, Nat.mod_eq_of_lt x.val_lt, lead]

def lowPart (N' : ℕ) (v : Point s N) : (Fin s → ℕ) × (Fin s → ZMod (2 ^ N)) := (fun j => (v.1 j).val % 2 ^ N', v.2)

def Cong (c : ℕ) (a a' : Fin s → ℤ_[2]) : Prop := ∀ j, (a j).toZModPow c = (a' j).toZModPow c

def LiesAlong (k : Point s N → α) (e₂ : Fin s → ℤ_[2]) (e : Fin s → ℝ) (Λ : ℝ) : Prop :=
  ∀ v v', k v = k v' → ∃ l : ℤ, |(l : ℝ)| ≤ Λ ∧ ∀ j, v.1 j - v'.1 j = l * (e₂ j).toZModPow N ∧
    ∃ w : ℤ, |((v.2 j).val - (v'.2 j).val - l * e j - w * 2 ^ N : ℝ)| ≤ 4 + ‖e‖

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C}

variable (G) in
structure Inside (y : L.SubspaceFlag) : Prop where
  const : y.In fun X => C X ∧ On G.sites X
  mean : y.mean = 0

structure IsDigitRamp {ι : Type} [Fintype ι] (M : Model G (Point s N)) (k₀ : Point s N → α) (R : L.SubspaceFlag) (R' : ι → L.SubspaceFlag) : Prop where
  inside : Inside G R
  inside' (i) : Inside G (R' i)
  norm_le : ‖R‖ ≤ N ^ 2
  norm_le' (i) : ‖R' i‖ ≤ N ^ 2
  moment : R.MomentLE (N ^ 10)
  moment' (i) : (R' i).MomentLE (N ^ 10)
  pair_le (Q : L.SubspaceFlag) : pair Q (M.flag k₀) ≤ ∑ i, (pair Q R - pair Q (R' i))

def Serves (M : Model G (Point s N)) (R R' : L.SubspaceFlag) (δ : ℝ) (e₂ : Fin s → ℤ_[2]) (e : Fin s → ℝ) (Λ : ℝ) : Prop :=
  ∃ k : Point s N → ℕ, LiesAlong k e₂ e Λ ∧ d2 (R + M.neg k) R' ≤ δ

end FiniteCoverTheory.Converse
