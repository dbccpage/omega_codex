import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G
open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem kaehlerD_pow_char_eq_zero (p : ℕ) [CharP F p] (x : F) : KaehlerDifferential.D k F (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

theorem kaehlerD_pBasis_sum (p : ℕ) [CharP F p] (t : F) (u : Fin p → F) :
    KaehlerDifferential.D k F (∑ s, u s ^ p * t ^ (s : ℕ)) =
      (∑ s : Fin p, ((s : ℕ) : F) * u s ^ p * t ^ ((s : ℕ) - 1)) •
        KaehlerDifferential.D k F t := by
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Derivation.leibniz, kaehlerD_pow_char_eq_zero p, smul_zero, add_zero, Derivation.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]
  congr 1
  ring

theorem kaehlerD_sub_algebraMap (t : F) (c : k) :
    KaehlerDifferential.D k F (t - algebraMap k F c) = KaehlerDifferential.D k F t := by
  rw [map_sub, Derivation.map_algebraMap, sub_zero]

theorem exists_valuation_sub_const_lt_one (z : HPlace k F) (hz : z.deg = 1) (a : F) (ha : z.1.valuation a ≤ 1) :
    ∃ c : k, z.1.valuation (a - algebraMap k F c) < 1 := by
  have h1 : (1 : F) ∈ z.ring := z.1.one_mem
  have ha' : a ∈ z.ring := (z.1.valuation_le_one_iff a).1 ha
  set P := (z.max).comap z.ring.subtype
  have hne : (Submodule.Quotient.mk ⟨1, h1⟩ : z.ring ⧸ P) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ z.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hz (Submodule.Quotient.mk ⟨a, ha'⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  change z.1.valuation (c • (1 : F) - a) < 1 at hc
  rw [← Valuation.map_neg, neg_sub, ← Algebra.algebraMap_eq_smul_one] at hc
  exact hc

end

end G
end PadicSections
