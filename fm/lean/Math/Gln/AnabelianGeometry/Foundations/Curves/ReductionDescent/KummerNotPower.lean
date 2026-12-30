import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_const_pow_mul_valuation_eq_one {E : Type} [Field E] [IsAlgClosed E] {O : ValuationSubring E}
    {F : Type} [Field F] [Algebra E F] {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb) (l : ℕ) (hl : 0 < l)
    (f : F) (hf : f ≠ 0) :
    ∃ d : E, d ≠ 0 ∧ f * (algebraMap E F d) ^ l ∈ G.A ∧
      G.A.valuation (f * (algebraMap E F d) ^ l) = 1 := by
  obtain ⟨c, hc⟩ := G.val_surj f
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hf hc
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hl
  have he0 : e ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne'] at he; exact inv_ne_zero hc0 he.symm
  have h1 : G.A.valuation (f * (algebraMap E F e) ^ l) = 1 := by
    rw [map_mul, hc, ← map_pow, he, ← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
  exact ⟨e, he0, (ValuationSubring.valuation_le_one_iff _ _).1 h1.le, h1⟩

theorem place_valuation_const_eq_one₅ {E : Type} [Field E] {F : Type} [Field F] [Algebra E F]
    (V : HPlace E F) (d : E) (hd : d ≠ 0) : V.1.valuation (algebraMap E F d) = 1 := by
  apply le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 d))
  have h2 := (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 d⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : V.1.valuation (algebraMap E F d) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hd
  exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2

theorem isDivisorDivisibleOff_mul_const_pow {E : Type} [Field E] {F : Type} [Field F] [Algebra E F]
    (S : Set (HPlace E F)) (l : ℕ) (f : F) (d : E) (hd : d ≠ 0) (h : IsDivisorDivisibleOff S l f) :
    IsDivisorDivisibleOff S l (f * (algebraMap E F d) ^ l) := by
  obtain ⟨hf, D, hD, hl⟩ := h
  refine ⟨mul_ne_zero hf (pow_ne_zero _ ((map_ne_zero _).2 hd)), D, fun V t ht => ?_, hl⟩
  rw [map_mul, map_pow, place_valuation_const_eq_one₅ V d hd, one_pow, mul_one, hD V t ht]

theorem not_exists_pow_eq_of_kummer_finrank {E F K : Type} [Field E] [IsAlgClosed E] [Field F] [Field K]
    [Algebra E F] [Algebra F K] [Algebra E K] [IsScalarTower E F K] (l : ℕ) (hl : 1 < l)
    (hK : Module.finrank F K = l) (y : K) (f : F) (hy : y ^ l = algebraMap F K f)
    (hadj : IntermediateField.adjoin F ({y} : Set K) = ⊤) : ¬ ∃ c : F, c ^ l = f := by
  rintro ⟨c, rfl⟩
  have hyb : y ∈ (⊥ : IntermediateField F K) := by
    rw [IntermediateField.mem_bot]
    by_cases hc : c = 0
    · subst hc
      rw [zero_pow (by omega), map_zero] at hy
      exact ⟨0, by rw [map_zero, pow_eq_zero_iff (by omega) |>.1 hy]⟩
    · set z := y / algebraMap F K c with hz
      have hcK : algebraMap F K c ≠ 0 := (map_ne_zero _).2 hc
      have hz1 : z ^ l = 1 := by rw [hz, div_pow, hy, map_pow, div_self (pow_ne_zero _ hcK)]
      have hint : IsIntegral E z := by
        refine ⟨Polynomial.X ^ l - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
        simp [hz1]
      have hdeg := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)
      obtain ⟨e, he⟩ := minpoly.mem_range_of_degree_eq_one E z hdeg
      refine ⟨algebraMap E F e * c, ?_⟩
      rw [map_mul, ← IsScalarTower.algebraMap_apply, he, hz, div_mul_cancel₀ _ hcK]
  have hbot : (⊥ : IntermediateField F K) = ⊤ := by
    rw [← hadj, eq_comm, IntermediateField.adjoin_simple_eq_bot_iff]; exact hyb
  rw [IntermediateField.bot_eq_top_iff_finrank_eq_one] at hbot
  omega

end G
end PadicSections
