import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.ExponentCount
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Weight

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem monomial_mem_riemannRochSpace_single {p : ℕ} (hp : p ≠ 0) (f : K[X]) (z y : Y) (P : B.HPlace K Y)
    (hoff : ∀ V : B.HPlace K Y, V ≠ P → z ∈ V.1 ∧ y ∈ V.1)
    (hPv : ∀ t : Y, B.IsUnif P t → P.1.valuation z = P.1.valuation t ^ (-(p : ℤ)) ∧
      P.1.valuation y = P.1.valuation t ^ (-(f.natDegree : ℤ)))
    (hz0 : z ≠ 0) (n i j : ℕ) (hij : p * i + f.natDegree * j ≤ n) :
    B.InL (Finsupp.single P (n : ℤ)) (z ^ i * y ^ j) := by
  intro V t ht
  by_cases hV : V = P
  · subst hV
    obtain ⟨h1, h2⟩ := hPv t ht
    have ht0 : V.1.valuation t ≠ 0 := by
      intro h0
      rw [h0, zero_zpow _ (neg_ne_zero.mpr (by exact_mod_cast hp))] at h1
      exact hz0 ((Valuation.zero_iff _).mp h1)
    simp only [Finsupp.single_eq_same]
    rw [map_mul, map_pow, map_pow, h1, h2, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ ht0]
    apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr ht0) ht.1.le
    have : ((p * i + f.natDegree * j : ℕ) : ℤ) ≤ n := by exact_mod_cast hij
    push_cast at this
    linarith
  · have h0 : (Finsupp.single P (n : ℤ)) V = 0 := by simp [Ne.symm hV]
    rw [h0, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff _).2
      (V.1.mul_mem _ _ (V.1.pow_mem (hoff V hV).1 i) (V.1.pow_mem (hoff V hV).2 j))

theorem card_weightedExponentSet_le_finrank [IsAlgClosed K] {p : ℕ} (hp : p.Prime) (f : K[X])
    (hd : 0 < f.natDegree) (hpd : ¬ p ∣ f.natDegree) (z y : Y) (hz : Transcendental K z)
    (hy : y ^ p - y = aeval z f) (P : B.HPlace K Y) (hzP : z ∉ P.1)
    (hoff : ∀ V : B.HPlace K Y, V ≠ P → z ∈ V.1 ∧ y ∈ V.1)
    (hPv : ∀ t : Y, B.IsUnif P t → P.1.valuation z = P.1.valuation t ^ (-(p : ℤ)) ∧
      P.1.valuation y = P.1.valuation t ^ (-(f.natDegree : ℤ)))
    (n : ℕ) (hfd : FiniteDimensional K (B.LSp (Finsupp.single P (n : ℤ)))) :
    (WeightedExponentSet p f.natDegree n).card ≤
      Module.finrank K (B.LSp (Finsupp.single P (n : ℤ))) := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  set S := WeightedExponentSet p f.natDegree n with hS
  have hSmem : ∀ q ∈ S, p * q.1 + f.natDegree * q.2 ≤ n ∧ q.2 < p := by
    intro q hq
    simp only [hS, WeightedExponentSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hq
    exact ⟨hq.2, hq.1.2⟩
  let v : S → B.LSp (Finsupp.single P (n : ℤ)) := fun q =>
    ⟨z ^ q.1.1 * y ^ q.1.2, Submodule.subset_span
      (monomial_mem_riemannRochSpace_single hp.ne_zero f z y P hoff hPv hz0 n _ _ (hSmem q.1 q.2).1)⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hY : ∑ q : S, g q • (z ^ q.1.1 * y ^ q.1.2) = 0 := by
      have := congrArg Subtype.val hg
      simpa [v] using this
    set R : K[X][X] := ∑ q : S, C (C (g q) * X ^ q.1.1) * X ^ q.1.2 with hR
    have hevR : BivariateAeval z y R = ∑ q : S, g q • (z ^ q.1.1 * y ^ q.1.2) := by
      simp only [hR, map_sum, map_mul, map_pow, bivariateAeval_X, bivariateAeval_C,
        aeval_C, aeval_X, Algebra.smul_def]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hRdeg : R.natDegree < p := by
      have : R.natDegree ≤ p - 1 := by
        apply natDegree_sum_le_of_forall_le
        intro q _
        refine (natDegree_C_mul_X_pow_le _ _).trans ?_
        have := (hSmem q.1 q.2).2; omega
      have := hp.two_le; omega
    have hR0 := eq_zero_of_bivariateAeval_eq_zero_of_natDegree_lt p hp f hd hpd z y hz hy P hzP R hRdeg (hevR.trans hY)
    intro q
    have hc := congrArg (fun R : K[X][X] => (R.coeff q.1.2).coeff q.1.1) hR0
    simp only [hR, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single q] at hc
    · simpa using hc
    · intro b _ hb
      by_cases h2 : q.1.2 = b.1.2
      · rw [if_pos h2, coeff_C_mul_X_pow, if_neg]
        intro h1; apply hb; exact Subtype.ext (Prod.ext h1.symm h2.symm)
      · rw [if_neg h2, coeff_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  have := hli.fintype_card_le_finrank
  simpa using this

end

end G
end PadicSections
