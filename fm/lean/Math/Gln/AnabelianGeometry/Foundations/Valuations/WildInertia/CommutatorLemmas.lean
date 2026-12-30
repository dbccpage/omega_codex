import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.CongruentToOne
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AutomorphismPeriods
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.FiniteFormStatements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem valuation_prod_pow_apply_lt_one {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : FixesValuationSubring g W) {x : A}
    (hx : W.valuation x < 1) :
    ∀ k : ℕ, 1 ≤ k → W.valuation (∏ i ∈ Finset.range k, (g ^ i) x) < 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa using hx
  | succ k _ ih =>
    rw [Finset.prod_range_succ, map_mul]
    have h2 : W.valuation ((g ^ k) x) ≤ 1 :=
      ((val_lt_map (fixesValuationSubring_pow hg k) x).mpr hx).le
    calc _ ≤ W.valuation (∏ i ∈ Finset.range k, (g ^ i) x) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact ih

theorem valuation_map_mul_inv_eq_one [Algebra.IsAlgebraic E A] {g : GaloisClosureAutGroup E A} {W : ValuationSubring A}
    (hg : FixesValuationSubring g W) {a : A} (ha : a ≠ 0) : W.valuation (g a * a⁻¹) = 1 := by
  set c := g a * a⁻¹ with hcd
  have hga : g a = c * a := by rw [hcd]; field_simp
  obtain ⟨d, hd1, hd⟩ := exists_closureAut_pow_apply_eq_self g a
  have hgi : ∀ (i : ℕ) (x : A), g ((g ^ i) x) = (g ^ (i + 1)) x := fun i x => by
    rw [pow_succ', AlgEquiv.mul_apply]
  have hprod : ∀ k : ℕ, (g ^ k) a = (∏ i ∈ Finset.range k, (g ^ i) c) * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_prod, Finset.prod_range_succ']
      simp only [hgi, pow_zero, AlgEquiv.one_apply]
      rw [hga]; ring
  have h1 : ∏ i ∈ Finset.range d, (g ^ i) c = 1 := by
    have := hprod d
    rw [hd] at this
    exact (mul_eq_right₀ ha).mp this.symm
  rcases lt_trichotomy (W.valuation c) 1 with hlt | heq | hgt
  · have := valuation_prod_pow_apply_lt_one hg hlt d hd1
    rw [h1, map_one] at this
    exact absurd this (lt_irrefl _)
  · exact heq
  · have hc0 : W.valuation c ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have hinv : W.valuation c⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    have := valuation_prod_pow_apply_lt_one hg hinv d hd1
    simp only [map_inv₀] at this
    rw [Finset.prod_inv_distrib, h1, inv_one, map_one] at this
    exact absurd this (lt_irrefl _)

theorem isCongruentOneAt_map_mul_inv {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : IsInertiaElement g W) {u : A}
    (hu : W.valuation u = 1) : IsCongruentOneAt W (g u * u⁻¹) := by
  have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
  have huW : u ∈ W := (ValuationSubring.valuation_le_one_iff _ _).mp hu.le
  unfold IsCongruentOneAt
  have e : g u * u⁻¹ - 1 = (g u - u) * u⁻¹ := by field_simp
  rw [e, map_mul, map_inv₀, hu, inv_one, mul_one]
  exact hg.2 u huW

end G
end PadicSections
