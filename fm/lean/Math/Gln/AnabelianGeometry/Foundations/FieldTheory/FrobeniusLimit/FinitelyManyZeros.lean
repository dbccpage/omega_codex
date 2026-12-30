import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PlacesBoundedDegree

noncomputable section

namespace PadicSections
namespace G
namespace ClosureZerosFinite

open B

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem finite_places_valuation_lt_one₆ (hK : B.IsFunField ka K) {y : K} (hy : y ≠ 0) :
    {V : B.HPlace ka K | V.1.valuation y < 1}.Finite := by
  by_cases ht : Transcendental ka y
  · exact finite_zeros_of_transcendental hK ht
  · obtain ⟨c, rfl⟩ := hK.2.2 y (not_not.1 ht)
    have hc : c ≠ 0 := by rintro rfl; simp at hy
    refine Set.finite_empty.subset ?_
    intro V hV
    have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
    rw [map_inv₀, map_inv₀] at h1
    have h0 : V.1.valuation (algebraMap ka K c) ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    exact absurd ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1) (not_le.2 hV)

theorem pole_fin (hK : B.IsFunField ka K) (y : K) : {V : B.HPlace ka K | y ∉ V.1}.Finite := by
  by_cases hy : y = 0
  · subst hy; exact Set.finite_empty.subset fun V hV => hV V.1.zero_mem
  · refine (finite_places_valuation_lt_one₆ hK (inv_ne_zero hy)).subset ?_
    intro V hV
    simp only [Set.mem_ofPred_eq] at hV ⊢
    rw [← V.1.valuation_le_one_iff, not_le] at hV
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hV

def Bad (a : HE.Cl K) : Set (ValuationSubring K) :=
  {s | ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u = s ∧ u.valuation a < 1}

theorem aeval_mem (u : ValuationSubring (HE.Cl K)) {a : HE.Cl K} (ha : a ∈ u) (Q : Polynomial K)
    (hQ : ∀ i, algebraMap K (HE.Cl K) (Q.coeff i) ∈ u) : Polynomial.aeval a Q ∈ u := by
  rw [Polynomial.aeval_eq_sum_range]
  refine u.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact u.mul_mem _ _ (hQ i) (u.pow_mem ha _)

theorem bad_finite (hK : B.IsFunField ka K) {a : HE.Cl K} (ha : a ≠ 0) : (Bad a).Finite := by
  classical
  have hI : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  set P := minpoly K a with hP
  have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hI ha
  let T : Set (B.HPlace ka K) := {V | V.1.valuation (P.coeff 0) < 1} ∪
    ⋃ i ∈ Finset.range (P.natDegree + 1), {V | P.coeff i ∉ V.1}
  have hT : T.Finite := (finite_places_valuation_lt_one₆ hK hc0).union
    (Set.Finite.biUnion (Finset.range _).finite_toSet fun i _ => pole_fin hK _)
  refine (hT.image Subtype.val).subset ?_
  rintro s ⟨u, hu, rfl, hv⟩
  let V : B.HPlace ka K := ⟨HE.below u, algebraMap_finite_mem_below u, below_ne_top₂ u hu⟩
  refine ⟨V, ?_, rfl⟩
  by_contra hV
  have h0 : ¬ V.1.valuation (P.coeff 0) < 1 := fun h => hV (Or.inl h)
  have hcoef : ∀ i ∈ Finset.range (P.natDegree + 1), P.coeff i ∈ V.1 := fun i hi => by
    by_contra hc
    exact hV (Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, hc⟩))
  have hall : ∀ i, algebraMap K (HE.Cl K) (P.coeff i) ∈ u := by
    intro i
    by_cases hi : i ≤ P.natDegree
    · exact hcoef i (Finset.mem_range.2 (by omega))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact u.zero_mem
  have hau : a ∈ u := (u.valuation_le_one_iff _).1 hv.le
  have hdiv : ∀ i, algebraMap K (HE.Cl K) (P.divX.coeff i) ∈ u := fun i => by
    rw [Polynomial.coeff_divX]; exact hall _
  have hQ := aeval_mem u hau P.divX hdiv
  have hroot : Polynomial.aeval a P = 0 := minpoly.aeval K a
  have e := Polynomial.divX_mul_X_add P
  have he : algebraMap K (HE.Cl K) (P.coeff 0) = -(Polynomial.aeval a P.divX * a) := by
    have := congrArg (Polynomial.aeval a) e
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hroot] at this
    linear_combination this
  apply h0
  rw [show V.1 = (u.comap (algebraMap K (HE.Cl K))) from rfl, comap_valuation_lt_one_iff_map, he,
    Valuation.map_neg, map_mul]
  calc u.valuation (Polynomial.aeval a P.divX) * u.valuation a ≤ 1 * u.valuation a :=
        mul_le_mul_left ((u.valuation_le_one_iff _).2 hQ) _
    _ < 1 := by rw [one_mul]; exact hv

end ClosureZerosFinite
end G
end PadicSections
