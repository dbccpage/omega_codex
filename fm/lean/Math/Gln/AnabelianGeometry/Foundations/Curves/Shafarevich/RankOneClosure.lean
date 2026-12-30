import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.AlgebraicNumbers.RankOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.EmbeddingValuationRing

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.V _root_.PadicSections.K IsLocalRing

variable {K : Type} [Field K] [NumberField K]

theorem valuation_natCast_eq_one_of_primes (u : ValuationSubring (AlgebraicClosure K))
    (h : ∀ p : ℕ, p.Prime → u.valuation (p : AlgebraicClosure K) = 1) :
    ∀ n : ℕ, n ≠ 0 → u.valuation (n : AlgebraicClosure K) = 1 := by
  intro n
  induction n using induction_on_primes with
  | zero => intro h0; exact absurd rfl h0
  | one => intro _; simp
  | prime_mul p a hp ih =>
    intro hpa
    have ha : a ≠ 0 := by rintro rfl; simp at hpa
    rw [Nat.cast_mul, map_mul, h p hp, ih ha, one_mul]

theorem exists_prime_valuation_lt_one (u : ValuationSubring (AlgebraicClosure K)) (hu : u ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ u.valuation (p : AlgebraicClosure K) < 1 := by
  by_contra hc
  push Not at hc
  have h1 : ∀ p : ℕ, p.Prime → u.valuation (p : AlgebraicClosure K) = 1 := fun p hp =>
    le_antisymm ((u.valuation_le_one_iff _).2 (natCast_mem u p)) (hc p hp)
  have hq : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ u := by
    intro q
    rw [Rat.cast_def, div_eq_mul_inv]
    refine MulMemClass.mul_mem (intCast_mem u _) ((u.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, valuation_natCast_eq_one_of_primes u h1 q.den q.den_nz, inv_one]
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  apply hu
  rw [eq_top_iff]
  intro a _
  let φ : ℚ →+* u := (algebraMap ℚ (AlgebraicClosure K)).codRestrict u hq
  have hcomp : (algebraMap u (AlgebraicClosure K)).comp φ = algebraMap ℚ (AlgebraicClosure K) := by
    ext q; rfl
  have hint : IsIntegral u a := by
    refine ⟨(minpoly ℚ a).map φ, (minpoly.monic (Algebra.IsIntegral.isIntegral a)).map φ, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact minpoly.aeval ℚ a
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := u) (K := AlgebraicClosure K)).1 hint
  rw [← hy]; exact y.2

theorem closedRk1_of_ne_top (u : ValuationSubring (AlgebraicClosure K)) (hu : u ≠ ⊤) : ClosedRk1 (AlgebraicClosure K) u := by
  obtain ⟨p, hp, hvp⟩ := exists_prime_valuation_lt_one u hu
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  exact ⟨inferInstance, inferInstance, hu, TowRedPtC_res u, closureValuationRankOne_holds K p hp u hvp⟩

end PadicSections.G.ReductionWithoutDefect
