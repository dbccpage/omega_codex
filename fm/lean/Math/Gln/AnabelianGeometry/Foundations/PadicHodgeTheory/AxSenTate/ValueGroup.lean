import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem AxV_A_norm {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (a : ℂ_[l]) (ha : a ∈ k.1) (ha0 : a ≠ 0) :
    ∃ z : ℤ, ‖a‖ = (l : ℝ) ^ ((z : ℝ) / (Module.finrank ℚ_[l] k.1 : ℝ)) := by
  haveI : FiniteDimensional ℚ_[l] k.1 := k.2
  haveI : Algebra.IsAlgebraic ℚ_[l] k.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k.1
  set a' : k.1 := ⟨a, ha⟩
  have ha'0 : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hint : IsIntegral ℚ_[l] a' := Algebra.IsIntegral.isIntegral a'
  have hn : ‖a‖ = ‖a'‖ := rfl
  rw [hn, NormedAlgebra.norm_eq_spectralNorm ℚ_[l], spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  have hc0 := minpoly.coeff_zero_ne_zero hint ha'0
  rw [Padic.norm_eq_zpow_neg_valuation hc0]
  obtain ⟨q, hq⟩ := minpoly.degree_dvd hint
  have hD : Module.finrank ℚ_[l] k.1 = (minpoly ℚ_[l] a').natDegree * q := hq
  have hdeg0 : 0 < (minpoly ℚ_[l] a').natDegree := minpoly.natDegree_pos hint
  have hD0 : 0 < Module.finrank ℚ_[l] k.1 := Module.finrank_pos
  have hq0 : 0 < q := by rw [hD] at hD0; exact Nat.pos_of_mul_pos_left hD0
  refine ⟨(-((minpoly ℚ_[l] a').coeff 0).valuation) * (q : ℤ), ?_⟩
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rw [← Real.rpow_intCast, ← Real.rpow_mul hl.le, hD]
  congr 1
  push_cast
  field_simp

end PadicSections.G.SectionDatumSenTheory
