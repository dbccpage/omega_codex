import Gln.GaussianModel.AllRanks.RestrictionOfScalars.NumberFieldDatum
import Gln.GaussianModel.AllRanks.Limit.Defs
import Gln.GaussianModel.AllRanks.Chain.Defs

namespace Grand.Limit

class Places (n : outParam ℕ) (P : Type) extends Divisors P where
  chain : P → Chain n
  chain_injective (P) : Function.Injective chain
  mem_units {u : P → ℝ} : u ∈ units ↔ ∃ φ, u = fun p => (chain p).G φ
  order (P) : ℕ
  abs_G_le (φ : Test (Fin n) ℝ) (p : P) : |(chain p).G φ| ≤ φ.gauge order * majorant p
  abs_mirror_G_le (φ : Test (Fin n) ℝ) (p : P) : |(chain p).mirror.G φ| ≤ φ.gauge order * majorant p

export Places (chain chain_injective mem_units order abs_G_le abs_mirror_G_le)

variable {n : ℕ} {P : Type} [Places n P]

noncomputable abbrev z (p : P) : ℝ := (chain p).z

noncomputable abbrev z' (p : P) : ℝ := (chain p).mirror.z

def IsFiniteMax (H : P → ℝ) : Prop := ∃ (s : Finset (Exponent n)) (h : s.Nonempty), H = fun p => s.sup' h (chain p).val

end Grand.Limit
