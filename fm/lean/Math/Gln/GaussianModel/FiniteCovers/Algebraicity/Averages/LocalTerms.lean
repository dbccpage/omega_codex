import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open FiniteCoverTheory.Flags
open scoped ENNReal
variable {G : Type} {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

structure IsMarking (Split : ℕ → Prop) {α : Type*} [Zero α] (C : ℕ × G → α) : Prop where
  supp : ∃ A : Finset ℕ, ∀ v : ℕ × G, v.1 ∉ A → C v = 0
  unsplit (p : ℕ) (γ γ' : G) : ¬Split p → C (p, γ) = C (p, γ')

structure MarkedAt (Split Good : ℕ → Prop) (A : Finset ℕ) {α : Type*} [Zero α] (C : ℕ × G → α) : Prop where
  good : ∀ q ∈ A, Good q
  zero (v : ℕ × G) : v.1 ∉ A → C v = 0
  unsplit (p : ℕ) (γ γ' : G) : ¬Split p → C (p, γ) = C (p, γ')

def mass (f : ℕ × G → ℝ) : ℝ := (∑ᶠ v, f v) / Nat.card G

def turn [Group G] (C : ℕ × G → GaussianFoundations.Flag L) (s : ℝ) (σ : G) (v : ℕ × G) : GaussianFoundations.Flag L := ((s : ℝ) • C (v.1, v.2 * σ⁻¹))

class Preaverages (G : outParam Type) (L : Type) [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] where
  height : GaussianFoundations.Flag L → ℝ≥0∞
  Neutral : GaussianFoundations.Flag L → Prop
  J : ℕ × G → GaussianFoundations.Flag L → GaussianFoundations.Flag L → ℝ
  av : (ℕ × G → GaussianFoundations.Flag L) → GaussianFoundations.Flag L

export Preaverages (height Neutral J av)

section
variable [Preaverages G L]

def loc (C : ℕ × G → GaussianFoundations.Flag L) (y : GaussianFoundations.Flag L) : ℝ := mass fun v => J v y (C v)

def deg (C : ℕ × G → GaussianFoundations.Flag L) (y : GaussianFoundations.Flag L) : ℝ := loc C y - (height y).toReal

def translateAverage [Group G] (C : ℕ × G → GaussianFoundations.Flag L) (s : ℝ) (σ : G) : GaussianFoundations.Flag L := ((s⁻¹ : ℝ) • av (turn C s σ))

end

class Averages (G : outParam Type) (Split : outParam (ℕ → Prop)) (L : Type) [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] extends Preaverages G L where
  total_one : GaussianFoundations.rk (⊤ : L) = 1
  height_dil {t : ℝ} (y) : 0 ≤ t → height ((t : ℝ) • y : GaussianFoundations.Flag _) = .ofReal t * height y
  height_shift (y) (t : ℝ) : height (GaussianFoundations.Flag.shift y t) = height y
  height_add_le₂ (y z) : height (y + z : GaussianFoundations.Flag _) ≤ height y + height z
  height_neutral {y} : Neutral y → height y = 0
  neutral_zero : Neutral 0
  neutral_dil {t : ℝ} {y} : 0 ≤ t → Neutral y → Neutral ((t : ℝ) • y : GaussianFoundations.Flag _)
  neutral_shift {y} (t : ℝ) : Neutral y → Neutral (GaussianFoundations.Flag.shift y t)
  neutral_flag_add {y z} : Neutral y → Neutral z → Neutral (y + z : GaussianFoundations.Flag _)
  neutral_sup {y z} : Neutral y → Neutral z → Neutral (y ⊔ z)
  neutral_inf {y z} : Neutral y → Neutral z → Neutral (y ⊓ z)
  isClosed_neutral : IsClosed {y | Neutral y}
  J_generic {v : ℕ × G} (y m) : ¬v.1.Prime → J v y m = GaussianFoundations.Flag.pair y m
  J_eq_of_not_split {p : ℕ} (γ γ' : G) (y m) : ¬Split p → J (p, γ) y m = J (p, γ') y m
  J_dil (v) {t : ℝ} (y m) : 0 ≤ t → J v ((t : ℝ) • y : GaussianFoundations.Flag _) m = t * J v y m
  J_zero (v y) : J v y 0 = 0
  J_shift (v y m) (a b : ℝ) : J v (GaussianFoundations.Flag.shift y a) (GaussianFoundations.Flag.shift m b) = J v y m + a * GaussianFoundations.Flag.mean m + b * GaussianFoundations.Flag.mean y + a * b
  pair_le_J (v y m) : GaussianFoundations.Flag.pair y m ≤ J v y m
  J_neutral (v) {y m} : Neutral y → Neutral m → J v y m = GaussianFoundations.Flag.pair y m
  J_quad (v y y' m m') : |J v y m - J v y m' - J v y' m + J v y' m'| ≤ dist y y' * dist m m'
  J_add_pair_le (v y) {m m'} : Neutral m → Neutral m' → J v y m + GaussianFoundations.Flag.pair y m' ≤ J v y (m + m' : GaussianFoundations.Flag _)
  J_anti (v y m) {s t : ℝ} : 0 < s → s ≤ t → J v y ((t : ℝ) • m : GaussianFoundations.Flag _) / t ≤ J v y ((s : ℝ) • m : GaussianFoundations.Flag _) / s
  deg_flag_add {C : ℕ × G → GaussianFoundations.Flag L} {y z} : IsMarking Split C → height y ≠ ∞ → height z ≠ ∞ →
    deg C y + deg C z ≤ deg C (y + z : GaussianFoundations.Flag _)
  heightAverageNeTop {C : ℕ × G → GaussianFoundations.Flag L} : IsMarking Split C → height (av C) ≠ ∞
  deg_average {C : ℕ × G → GaussianFoundations.Flag L} : IsMarking Split C → deg C (av C) = ‖av C‖ ^ 2
  deg_le {C : ℕ × G → GaussianFoundations.Flag L} {y} : IsMarking Split C → height y ≠ ∞ → deg C y ≤ GaussianFoundations.Flag.pair y (av C)
  averageMono {C C' : ℕ × G → GaussianFoundations.Flag L} : IsMarking Split C → IsMarking Split C' → (∀ v, C v ≤ C' v) → av C ≤ av C'

export Averages (total_one height_dil height_shift height_add_le₂ height_neutral neutral_zero neutral_dil neutral_shift
  neutral_flag_add neutral_sup neutral_inf isClosed_neutral J_generic J_eq_of_not_split J_dil J_zero J_shift pair_le_J J_neutral J_quad
  J_add_pair_le J_anti deg_flag_add heightAverageNeTop deg_average deg_le averageMono)

end FiniteCoverTheory.DivisibilityMarkings.Av
