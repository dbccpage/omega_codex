import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.RiemannRochSpaceGrowth
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField

noncomputable section

namespace PadicSections
namespace V

open B

theorem aeval_mem_valuationSubring₄ {K FK : Type*} [Field K] [Field FK] [Algebra K FK]
    (A : ValuationSubring FK) (hK : ∀ c : K, algebraMap K FK c ∈ A) {x : FK} (hx : x ∈ A)
    (p : Polynomial K) : Polynomial.aeval x p ∈ A := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK _) (pow_mem hx _)

theorem exists_residue_relation_of_polynomial_relation {K FK ι : Type*} [Field K] [Field FK] [Algebra K FK]
    (A : ValuationSubring FK) (hK : ∀ c : K, algebraMap K FK c ∈ A) {x : FK} (hx0 : x ≠ 0)
    (hx : A.valuation x < 1) (t : Finset ι) (y : ι → FK) (hy : ∀ i ∈ t, y i ∈ A)
    (P : ι → Polynomial K) (i0 : ι) (hi0 : i0 ∈ t) (hP : P i0 ≠ 0)
    (hsum : ∑ i ∈ t, Polynomial.aeval x (P i) * y i = 0) :
    ∃ g : ι → K, (∃ i ∈ t, g i ≠ 0) ∧
      A.valuation (∑ i ∈ t, algebraMap K FK (g i) * y i) < 1 := by
  classical
  have hxA : x ∈ A := (A.valuation_le_one_iff x).1 hx.le
  have ht' : (t.filter fun i => P i ≠ 0).Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, hP⟩⟩
  obtain ⟨i1, hi1, hmin⟩ :=
    Finset.exists_min_image (t.filter fun i => P i ≠ 0) (fun i => (P i).natTrailingDegree) ht'
  have hdvd : ∀ i ∈ t, Polynomial.X ^ (P i1).natTrailingDegree ∣ P i := by
    intro i hi
    rw [Polynomial.X_pow_dvd_iff]
    intro e he
    by_cases hPi : P i = 0
    · rw [hPi, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
        (lt_of_lt_of_le he (hmin i (Finset.mem_filter.2 ⟨hi, hPi⟩)))
  choose! G hG using hdvd
  have hG1 : (G i1).coeff 0 ≠ 0 := by
    have h1 := hG i1 (Finset.mem_filter.1 hi1).1
    have h2 : (P i1).coeff (P i1).natTrailingDegree ≠ 0 :=
      mt Polynomial.trailingCoeff_eq_zero.1 (Finset.mem_filter.1 hi1).2
    generalize (P i1).natTrailingDegree = d at h1 h2
    rw [h1, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h2
    exact h2
  have hsum2 : ∑ i ∈ t, Polynomial.aeval x (G i) * y i = 0 := by
    have h3 : x ^ (P i1).natTrailingDegree * ∑ i ∈ t, Polynomial.aeval x (G i) * y i = 0 := by
      rw [Finset.mul_sum, ← hsum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hG i hi, map_mul, map_pow, Polynomial.aeval_X]
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hx0)
  refine ⟨fun i => (G i).coeff 0, ⟨i1, (Finset.mem_filter.1 hi1).1, hG1⟩, ?_⟩
  have hdecomp : ∑ i ∈ t, algebraMap K FK ((G i).coeff 0) * y i =
      -(x * ∑ i ∈ t, Polynomial.aeval x (Polynomial.divX (G i)) * y i) := by
    rw [eq_neg_iff_add_eq_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum2]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← Polynomial.divX_mul_X_add (G i)]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    ring
  rw [hdecomp, Valuation.map_neg, map_mul]
  have hw : ∑ i ∈ t, Polynomial.aeval x (Polynomial.divX (G i)) * y i ∈ A :=
    sum_mem fun i hi => mul_mem (aeval_mem_valuationSubring₄ A hK hxA _) (hy i hi)
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((A.valuation_le_one_iff _).2 hw)) hx


theorem residueField_finiteDimensional_place : PlaceResidueFieldFiniteDim := by
  intro K FK _ _ _ hF V
  classical
  obtain ⟨x, hx0, hx⟩ : ∃ x : FK, x ≠ 0 ∧ V.1.valuation x < 1 := by
    obtain ⟨a, ha⟩ : ∃ a, a ∉ V.1 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact V.2.2 (eq_top_iff.2 fun a _ => h a)
    have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ V.1.zero_mem)
    refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
    rw [map_inv₀]
    have h1 : 1 < V.1.valuation a := by
      rw [← not_le, V.1.valuation_le_one_iff]
      exact ha
    exact inv_lt_one_of_one_lt₀ h1
  have hxt : Transcendental K x := by
    intro halg
    obtain ⟨c, rfl⟩ := hF.2.2 x halg
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hx0 (map_zero _)
    have hu : IsUnit (⟨algebraMap K FK c, V.2.1 c⟩ : V.1) :=
      isUnit_iff_exists_inv.2 ⟨⟨algebraMap K FK c⁻¹, V.2.1 _⟩, Subtype.ext (by
        change algebraMap K FK c * algebraMap K FK c⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one])⟩
    have h1 := (V.1.valuation_eq_one_iff _).1 hu
    change V.1.valuation (algebraMap K FK c) = 1 at h1
    rw [h1] at hx
    exact lt_irrefl _ hx
  have hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set FK)) FK :=
    PadicSections.Y.Fin_fd hF hxt
  have key : ∀ s : Finset (V.ring ⧸ (V.max).comap V.ring.subtype),
      (LinearIndependent K fun i : s => (i : V.ring ⧸ (V.max).comap V.ring.subtype)) →
        s.card ≤ Module.finrank (IntermediateField.adjoin K ({x} : Set FK)) FK := by
    intro s hs
    have hlift : ∀ i : s, ∃ y : V.ring,
        Submodule.Quotient.mk (p := (V.max).comap V.ring.subtype) y = (i : V.ring ⧸ _) :=
      fun i => Submodule.Quotient.mk_surjective ((V.max).comap V.ring.subtype) i
    choose y hy using hlift
    have hli : LinearIndependent (IntermediateField.adjoin K ({x} : Set FK))
        (fun i : s => ((y i : V.ring) : FK)) := by
      rw [linearIndependent_iff']
      intro t f hsum i hi
      by_contra hfi
      have hrep : ∀ j : s, ∃ r q : Polynomial K, Polynomial.aeval x q ≠ 0 ∧
          ((f j : IntermediateField.adjoin K ({x} : Set FK)) : FK) * Polynomial.aeval x q =
            Polynomial.aeval x r := by
        intro j
        by_cases hj : f j = 0
        · exact ⟨0, 1, by simp, by simp [hj]⟩
        · obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) (α := x) ((f j : FK))).1 (f j).2
          have hq : Polynomial.aeval x q ≠ 0 := by
            intro h0
            apply hj
            apply Subtype.ext
            rw [hrq, h0, div_zero]
            rfl
          exact ⟨r, q, hq, by rw [hrq, div_mul_cancel₀ _ hq]⟩
      choose r q hq hrq using hrep
      have hPe : ∀ j ∈ t, Polynomial.aeval x (r j * ∏ k ∈ t.erase j, q k) =
          (f j : FK) * ∏ k ∈ t, Polynomial.aeval x (q k) := by
        intro j hj
        rw [map_mul, map_prod, ← Finset.mul_prod_erase t _ hj, ← hrq j]
        ring
      have hQ : ∏ k ∈ t, Polynomial.aeval x (q k) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun k _ => hq k
      have hsum' : ∑ j ∈ t, Polynomial.aeval x (r j * ∏ k ∈ t.erase j, q k) *
          ((y j : V.ring) : FK) = 0 := by
        have h2 : ∑ j ∈ t, Polynomial.aeval x (r j * ∏ k ∈ t.erase j, q k) * ((y j : V.ring) : FK) =
            (∏ k ∈ t, Polynomial.aeval x (q k)) * ∑ j ∈ t, f j • ((y j : V.ring) : FK) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hPe j hj, Algebra.smul_def, IntermediateField.algebraMap_apply]
          ring
        rw [h2, hsum, mul_zero]
      have hPi : r i * ∏ k ∈ t.erase i, q k ≠ 0 := by
        intro h0
        have h3 := hPe i hi
        rw [h0, map_zero] at h3
        exact mul_ne_zero (fun h => hfi (Subtype.ext h)) hQ h3.symm
      obtain ⟨g, ⟨j, hj, hgj⟩, hv⟩ := exists_residue_relation_of_polynomial_relation V.1 V.2.1 hx0 hx t
        (fun j => ((y j : V.ring) : FK)) (fun j _ => (y j).2) _ i hi hPi hsum'
      have hzero : ∑ j ∈ t, g j • ((j : s) : V.ring ⧸ (V.max).comap V.ring.subtype) = 0 := by
        have h4 : Submodule.Quotient.mk (p := (V.max).comap V.ring.subtype) (∑ j ∈ t, g j • y j) =
            ∑ j ∈ t, g j • ((j : s) : V.ring ⧸ (V.max).comap V.ring.subtype) := by
          rw [← Submodule.mkQ_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Submodule.mkQ_apply, hy]
        rw [← h4, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        have hc : ((∑ j ∈ t, g j • y j : V.ring) : FK) =
            ∑ j ∈ t, algebraMap K FK (g j) * ((y j : V.ring) : FK) := by
          rw [Submodule.coe_sum]
          simp only [Submodule.coe_smul, Algebra.smul_def]
        show V.1.valuation _ < 1
        rw [Submodule.subtype_apply, hc]
        exact hv
      exact hgj (linearIndependent_iff'.1 hs t g hzero j hj)
    have h5 := hli.fintype_card_le_finrank
    simpa using h5
  exact Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt (rank_le key) Cardinal.natCast_lt_aleph0)

end V
end PadicSections
