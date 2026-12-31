import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankLemmas.Tiling
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankLemmas.NormDivisibility
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part07

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP PeriodBoundGradedLattices.Gd
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem coverFamily_domination : CoverFamilyValuesStatement := by
  intro k S V β _ _ _ _ _ _ _ y fr e ind sp τ ν _ _ _ _ _ t ψ ε i o
  obtain ⟨D, hD⟩ := MumfordTateTateForms.LU.norm_dvd y fr ind sp t
  obtain ⟨δ, hδ⟩ := MumfordTateTateForms.LU.jet_lift y e D
  obtain ⟨n, hn⟩ := exists_nat_ge ((1 + ε) * (card τ + δ) / ε)
  obtain ⟨ψ', l, tr, rk⟩ := hδ ν ψ.1 n ψ.2
  obtain ⟨m, w, L, a, c⟩ := MumfordTateTateForms.LU.tile (fun s => ψ' (t s)) (δ * card ν) fun c z => by
    obtain ⟨q, q₀, d, g, hg⟩ := hD c fun h => z (i c h)
    have := rk q q₀ d
    rw [hg, map_mul, map_sum] at this
    simp only [map_mul, l, Matrix.smul_mul, Matrix.one_mul] at this
    rw [card_prod, Fintype.card_fin]
    exact this.trans (Nat.add_le_add_right (rank_mul_le_left _ _) _)
  refine ⟨n, m, ⟨ψ', l⟩, w, L, fun f x x' => ⟨(tr f x x').1, ?_⟩, a, ?_⟩
  · change (1 : Matrix _ _ k) x.1 x'.1 * ψ.1 f x.2 x'.2 = if (x.1 : ℕ) = x'.1 then ψ' f x x' else 0
    by_cases u : x.1 = x'.1
    · rw [(tr f x x').2 u, u, one_apply_eq, one_mul, if_pos rfl]
    · rw [one_apply_ne u, zero_mul, if_neg fun h => u (Fin.ext h)]
  rcases Nat.eq_zero_or_pos (card ν) with z | z
  · rw [z, Nat.cast_zero, mul_zero]; positivity
  have z : (1 : ℝ) ≤ card ν := by exact_mod_cast z
  have c : ((n : ℝ) + 1) * card ν ≤ card τ * m + card τ + δ * card ν := by rw [card_prod, Fintype.card_fin] at c; exact_mod_cast c
  rw [div_le_iff₀ o] at hn
  have p : (card τ : ℝ) ≤ card τ * card ν := le_mul_of_one_le_right (Nat.cast_nonneg _) z
  nlinarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans z), mul_le_mul_of_nonneg_left c o.le, mul_le_mul_of_nonneg_left p o.le]

end TranscendenceDegreeOne.E
