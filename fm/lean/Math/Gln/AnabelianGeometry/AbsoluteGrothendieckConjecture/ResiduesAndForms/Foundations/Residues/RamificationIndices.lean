import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem valuation_eq_of_isUnif₂₄ (V : Place k F) {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2.2 t ht.2.1) (ht.2.2 t' ht'.2.1)

theorem exists_valuation_eq_unif_pow_of_pow_le (V : Place k F) {t : F} (ht : IsUnif V t) (n : ℕ) :
    ∀ a : F, a ≠ 0 → V.1.valuation a ≤ 1 → V.1.valuation t ^ n ≤ V.1.valuation a →
      ∃ e : ℕ, V.1.valuation a = V.1.valuation t ^ e := by
  have hvt0 : V.1.valuation t ≠ 0 := by simpa using ht.1
  induction n with
  | zero =>
    intro a _ ha1 hn
    exact ⟨0, le_antisymm ha1 (by simpa using hn)⟩
  | succ n ih =>
    intro a ha0 ha1 hn
    by_cases h1 : V.1.valuation a = 1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    have hlt : V.1.valuation a < 1 := lt_of_le_of_ne ha1 h1
    have hle : V.1.valuation a ≤ V.1.valuation t := ht.2.2 a hlt
    have hb0 : a / t ≠ 0 := div_ne_zero ha0 ht.1
    have hbv : V.1.valuation (a / t) = V.1.valuation a / V.1.valuation t := map_div₀ _ _ _
    obtain ⟨e, he⟩ := ih (a / t) hb0
      (by rw [hbv, div_le_one₀ (zero_lt_iff.mpr hvt0)]; exact hle)
      (by
        rw [hbv, le_div_iff₀ (zero_lt_iff.mpr hvt0), ← pow_succ]
        exact hn)
    refine ⟨e + 1, ?_⟩
    rw [pow_succ, ← he, hbv, div_mul_cancel₀ _ hvt0]

theorem exists_valuation_eq_unif_pow₃ (V : Place k F) {t : F} (ht : IsUnif V t) {a : F} (ha0 : a ≠ 0)
    (ha : V.1.valuation a ≤ 1) : ∃ e : ℕ, V.1.valuation a = V.1.valuation t ^ e := by
  by_cases h1 : V.1.valuation a = 1
  · exact ⟨0, by rw [h1, pow_zero]⟩
  obtain ⟨n, hn⟩ := cutex_arch V t a ht.2.1 ha0
  exact exists_valuation_eq_unif_pow_of_pow_le V ht n a ha0 ha hn

theorem exists_ramificationIndex_finitePlace (V : Place k F) {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) : ∃ e : ℕ, ∀ t : F, IsUnif V t →
      V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
        V.1.valuation t ^ e := by
  obtain ⟨t0, ht0⟩ := exists_isUnif_thm V
  have ha0 : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap (RatFunc k) F).injective).mpr
      (RatFunc.algebraMap_ne_zero hirr.ne_zero)
  obtain ⟨e, he⟩ := exists_valuation_eq_unif_pow₃ V ht0 ha0 (le_of_lt hV)
  exact ⟨e, fun t ht => by rw [he, valuation_eq_of_isUnif₂₄ V ht0 ht]⟩

theorem exists_ramificationIndex_infinitePlace (V : Place k F) (hV : LiesOverInfty V) : ∃ e : ℕ, ∀ t : F, IsUnif V t →
    V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)⁻¹ = V.1.valuation t ^ e := by
  obtain ⟨t0, ht0⟩ := exists_isUnif_thm V
  have hX0 : algebraMap (RatFunc k) F RatFunc.X ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap (RatFunc k) F).injective).mpr RatFunc.X_ne_zero
  have hle : V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact le_of_lt (inv_lt_one_of_one_lt₀ hV)
  obtain ⟨e, he⟩ := exists_valuation_eq_unif_pow₃ V ht0 (inv_ne_zero hX0) hle
  exact ⟨e, fun t ht => by rw [he, valuation_eq_of_isUnif₂₄ V ht0 ht]⟩

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
