import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.InertiaNormal
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.GeneratorStatements
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Uniformizer

namespace PadicSections
namespace G

theorem exists_valuation_frobenius_sub_lt_one (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (W : ValuationSubring A) (hW : W ≠ ⊤) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ u : E, algebraMap E A u ∈ W →
      W.valuation (algebraMap E A u ^ (p ^ N) - algebraMap E A u) < 1 := by
  obtain ⟨-, hfin, hch, hF, hAC⟩ := hS
  have : Algebra.IsAlgebraic E A := hAC.isAlgebraic
  set V0 := W.comap (algebraMap E A) with hV0d
  have hmem : ∀ c : E, c ∈ V0 ↔ algebraMap E A c ∈ W := fun c => ValuationSubring.mem_comap
  have hka : ∀ c : ka, algebraMap ka E c ∈ V0 := by
    intro c
    rw [hmem]
    have : Fintype ka := Fintype.ofFinite ka
    by_cases hc : c = 0
    · rw [hc, map_zero, map_zero]; exact W.zero_mem
    have h1 : 1 < Fintype.card ka := Fintype.one_lt_card
    refine mem_valuationSubring_of_pow_eq_one W (m := Fintype.card ka - 1) (by omega) ?_
    rw [← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one, map_one]
  have hV0 : V0 ≠ ⊤ := by
    intro h
    apply hW
    ext a
    simp only [ValuationSubring.mem_top, iff_true]
    refine mem_valuationSubring_of_isIntegral₁₀ W (fun e => ?_) (Algebra.IsAlgebraic.isAlgebraic (R := E) a).isIntegral
    rw [← hmem, h]; exact ValuationSubring.mem_top e
  let V : PadicSections.B.HPlace ka E := ⟨V0, hka, hV0⟩
  obtain ⟨D, hD, hres⟩ := exists_valuation_frobenius_sub_lt_one₂ ka E hF V
  let _ : Fintype ka := Fintype.ofFinite ka
  obtain ⟨r, -, hr⟩ := FiniteField.card ka p
  refine ⟨(r : ℕ) * D, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero r.ne_zero (by omega)), ?_⟩
  intro u hu
  have h1 := hres u ((hmem u).2 hu)
  rw [Nat.card_eq_fintype_card, hr, ← pow_mul] at h1
  rw [← map_pow, ← map_sub]
  set b := u ^ (p ^ ((r : ℕ) * D)) - u
  by_cases hb : b = 0
  · rw [hb, map_zero, map_zero]; exact zero_lt_one
  have hb' : algebraMap E A b ≠ 0 := by simpa using hb
  rw [valuation_lt_one_iff_mem_and_inv_not_mem₂ W _ hb']
  have h2 := (valuation_lt_one_iff_mem_and_inv_not_mem₂ V0 b hb).1 h1
  refine ⟨(hmem b).1 h2.1, fun h3 => h2.2 ?_⟩
  rw [hmem, map_inv₀]; exact h3

end G
end PadicSections
