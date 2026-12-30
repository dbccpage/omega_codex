import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.SupportsAndCounts
later_mathlib

open ModP ModP.DigitProfile FiltrationCone
open scoped NNReal

noncomputable section

variable {h s r : ℕ} {w : DigitProfile}

namespace ModP.DigitProfile

variable (h w) in
def take : DigitProfile :=
  ⟨fun j => if j < h then w j else 0, fun _ _ le μ => by grind [w.antitone le μ, zero_le, Profile.zero_apply]⟩

theorem take_apply (j μ) : w.take h j μ = if j < h then w j μ else 0 := DFunLike.ite_apply ..

theorem take_le (a : DigitProfile) (j : ℕ) : a.take j ≤ a :=
  le_def.2 fun i μ => by grind [take_apply, zero_le]

variable (s r w) in
def descending : DigitProfile :=
  ⟨fun j => ((r - s * j : ℕ) : ℝ≥0) • w j,
    fun _ _ le μ => mul_le_mul' (by gcongr) (w.antitone le μ)⟩

theorem descending_apply (j μ) : w.descending s r j μ = (r - s * j : ℕ) * w j μ := rfl

theorem monotone_descending : Monotone (w.descending s) :=
  fun _ _ _ _ _ => mul_le_mul_left (by gcongr) _

end ModP.DigitProfile
