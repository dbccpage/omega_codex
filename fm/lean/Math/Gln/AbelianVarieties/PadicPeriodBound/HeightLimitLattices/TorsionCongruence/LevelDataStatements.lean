import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitInequalityStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.Torsion

noncomputable section
namespace HeightLimitLattices
open AbcFoundations MumfordTateTateForms

def LevelDataOfTorsionData : Prop := ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Complex.I ∈ K → ∀ (n : ℕ) (X : GalRep K n) (k : ℕ),
  ∃ Ψ : (Fin (2 * k) → Fin n) → ℤ, (∃ v, Ψ ⬝ᵥ v = 1) ∧ ∀ (C c : ℝ), 0 < c → ∃ C' : ℝ, 0 < C' ∧
    ∀ (l' b N lam I N₀ : ℕ) (ν r : ℝ) (e : (Fin (2 * k) → Fin n) → ℤ), l'.Prime → 1 ≤ b → lam = l' ^ b → 1 ≤ I →
      N₀ = N * lam ^ I → 3 ≤ N₀ → 0 ≤ r → Level X C c ν N₀ → FixedMod X N e → ¬ FixedMod X (N * l') e →
      ∃ R : ℕ, (R : ℝ) ≤ C' * (r + Real.log N₀ ^ 3) ∧ Nonempty (Datum Ψ e C' ν r R N lam N₀)

def CoreHead : Prop := ∀ A : Arith, Degree A → CoreStatement

end HeightLimitLattices
