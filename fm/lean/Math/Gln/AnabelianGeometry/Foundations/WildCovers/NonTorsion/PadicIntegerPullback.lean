import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.HolomorphicForm
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

universe u

namespace PadicSections
namespace Y

open B
open scoped NNReal

section Pad
variable {K' : Type u} [Field K'] (q : ℕ) [Fact q.Prime] (ι : K' →+* ℂ_[q])

theorem mem_comap_padicComplexInt_iff₂ (x : K') :
    x ∈ (PadicComplexInt q).comap ι ↔ Valued.v (ι x) ≤ 1 := by
  rw [ValuationSubring.mem_comap]
  exact Valuation.mem_valuationSubring_iff _ _

theorem valuation_natCast_lt_one : Valued.v (ι (q : K')) < 1 := by
  rw [map_natCast, PadicComplex.valuation_p, one_div]
  have : (1 : ℝ≥0) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this

theorem valuation_natCast_pos : 0 < Valued.v (ι (q : K')) := by
  rw [map_natCast, PadicComplex.valuation_p, one_div]
  have : (0 : ℝ≥0) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  exact inv_pos.2 this

theorem closedRankOne_comap_padicComplexInt (hK : IsAlgClosed K') (h0 : CharZero K')
    (hk : IsAlgClosed (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι))) :
    V.ClosedRk1 K' ((PadicComplexInt q).comap ι) := by
  refine ⟨hK, h0, ?_, hk, ?_⟩
  · intro htop
    have hm : ((q : K')⁻¹) ∈ (PadicComplexInt q).comap ι := by
      rw [htop]; exact ValuationSubring.mem_top _
    rw [mem_comap_padicComplexInt_iff₂, map_inv₀, map_inv₀, inv_le_one₀ (valuation_natCast_pos q ι)] at hm
    exact absurd (valuation_natCast_lt_one q ι) (not_lt.2 hm)
  · intro x hx y hy
    by_cases hy0 : y = 0
    · exact ⟨1, by rw [hy0, pow_one]; exact Ideal.zero_mem _⟩
    have hy0' : (y : K') ≠ 0 := fun h => hy0 (Subtype.ext h)
    have hxv : 0 < Valued.v (ι (x : K')) := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff, map_eq_zero]
      exact fun h => hx (Subtype.ext h)
    have hyv : Valued.v (ι (y : K')) < 1 := by
      have hle : Valued.v (ι (y : K')) ≤ 1 := (mem_comap_padicComplexInt_iff₂ q ι _).1 y.2
      refine lt_of_le_of_ne hle (fun heq => ?_)
      apply (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hy))
      refine isUnit_iff_exists_inv.2
        ⟨⟨(y : K')⁻¹, (mem_comap_padicComplexInt_iff₂ q ι _).2 (by rw [map_inv₀, map_inv₀, heq, inv_one])⟩, ?_⟩
      apply Subtype.ext
      show (y : K') * (y : K')⁻¹ = 1
      exact mul_inv_cancel₀ hy0'
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hxv hyv
    refine ⟨n, (Ideal.mem_span_singleton').2 ⟨⟨(y : K') ^ n / x, ?_⟩, ?_⟩⟩
    · rw [mem_comap_padicComplexInt_iff₂, map_div₀, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ hn.le hxv.le
    · apply Subtype.ext
      have hx0 : (x : K') ≠ 0 := fun h => hx (Subtype.ext h)
      show (y : K') ^ n / x * x = (y : K') ^ n
      exact div_mul_cancel₀ _ hx0

theorem charP_residueField_comap_padicComplexInt :
    CharP (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) q := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : q.Prime)]
  rw [← map_natCast (IsLocalRing.residue ((PadicComplexInt q).comap ι)),
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have h1 : (q : K') * (b : K') = 1 := by
    have := congrArg (fun z : (PadicComplexInt q).comap ι => (z : K')) hb
    simpa using this
  have h2 : Valued.v (ι (q : K')) * Valued.v (ι (b : K')) = 1 := by
    rw [← map_mul, ← map_mul, h1, map_one, map_one]
  have hb1 : Valued.v (ι (b : K')) ≤ 1 := (mem_comap_padicComplexInt_iff₂ q ι _).1 b.2
  have := mul_lt_one_of_nonneg_of_lt_one_left zero_le (valuation_natCast_lt_one q ι) hb1
  rw [h2] at this
  exact lt_irrefl _ this

end Pad

end Y
end PadicSections
