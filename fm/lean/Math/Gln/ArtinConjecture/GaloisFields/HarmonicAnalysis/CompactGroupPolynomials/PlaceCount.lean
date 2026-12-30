import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.LocalSumsProductBound
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW ArtinGalois.AW.Places

set_option maxHeartbeats 800000 in
theorem sum_norm_sq_productBasis_le {V : Type} [Fintype V] {X : V → Type} {d : V → ℕ} (e : ∀ v, Fin (d v) → X v → ℂ)
    (j : ∀ v, Fin (d v) → ℕ) (q : V → ℕ) (hq : ∀ v, 2 ≤ q v) (l : ℝ) (A : Finset (∀ v, Fin (d v)))
    (hA : ∀ a ∈ A, ∏ v, ((q v : ℝ)) ^ j v (a v) ≤ l) (y : ∀ v, X v) :
    ∑ a ∈ A, ‖ProductBasisFunction e a y‖ ^ 2 ≤ l ^ 2 * ∏ v, ∑ b, ‖e v b (y v)‖ ^ 2 / (((q v : ℝ)) ^ j v b) ^ 2 := by
  have hqp : ∀ v, (0 : ℝ) < q v := fun v => by exact_mod_cast (by have := hq v; omega : 0 < q v)
  have key : ∀ a ∈ A, ‖ProductBasisFunction e a y‖ ^ 2 ≤ l ^ 2 * ∏ v, ‖e v (a v) (y v)‖ ^ 2 / (((q v : ℝ)) ^ j v (a v)) ^ 2 := by
    intro a ha
    have hP : 0 < ∏ v, ((q v : ℝ)) ^ j v (a v) := Finset.prod_pos fun v _ => pow_pos (hqp v) _
    have e1 : ‖ProductBasisFunction e a y‖ ^ 2 = (∏ v, ((q v : ℝ)) ^ j v (a v)) ^ 2 *
        ∏ v, ‖e v (a v) (y v)‖ ^ 2 / (((q v : ℝ)) ^ j v (a v)) ^ 2 := by
      rw [Finset.prod_div_distrib, Finset.prod_pow Finset.univ 2 (fun v => ((q v : ℝ)) ^ j v (a v)),
        mul_div_cancel₀ _ (pow_ne_zero _ hP.ne')]
      simp only [ProductBasisFunction, norm_prod, Finset.prod_pow]
    rw [e1]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP.le (hA a ha) 2)
      (Finset.prod_nonneg fun v _ => by positivity)
  calc ∑ a ∈ A, ‖ProductBasisFunction e a y‖ ^ 2 ≤ ∑ a ∈ A, l ^ 2 * ∏ v, ‖e v (a v) (y v)‖ ^ 2 / (((q v : ℝ)) ^ j v (a v)) ^ 2 :=
        Finset.sum_le_sum key
    _ ≤ ∑ a : (∀ v, Fin (d v)), l ^ 2 * ∏ v, ‖e v (a v) (y v)‖ ^ 2 / (((q v : ℝ)) ^ j v (a v)) ^ 2 :=
        by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          intro a _ _
          apply mul_nonneg (sq_nonneg l)
          apply Finset.prod_nonneg
          intro v _
          exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]

variable {B : Places}

def p1 (v : B.V) : B.P := ⟨(v, false, 1), fun h => absurd h Bool.false_ne_true⟩

lemma primePowerNorm_degreeOne_eq_q (v : B.V) : nm (p1 v) = B.q v := by simp [p1, nm, deg, pl]

lemma p1_inj : Function.Injective (p1 (B := B)) := fun v w h => by
  have := congrArg (fun p : B.P => p.1.1) h
  simpa [p1] using this

lemma fiber_card (hAx : B.HasBoundedNormMultiplicity) : ∃ M₀ : ℕ, ∀ (s : Finset B.V) (m : ℕ), (s.filter fun v => B.q v = m).card ≤ M₀ := by
  obtain ⟨-, M, hM⟩ := hAx
  refine ⟨M, fun s m => ?_⟩
  have h := Set.ncard_le_ncard_of_injOn (s := ((s.filter fun v => B.q v = m : Finset B.V) : Set B.V))
    (t := {p : B.P | nm p = m}) p1 (fun v hv => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hv
      simp [primePowerNorm_degreeOne_eq_q, hv.2]) (p1_inj.injOn) (hM m).1
  rw [Set.ncard_coe_finset] at h
  exact h.trans (hM m).2

lemma inv_sq_sum (hAx : B.HasBoundedNormMultiplicity) : ∃ M₀ : ℕ, ∀ s : Finset B.V, ∑ v ∈ s, 1 / (B.q v : ℝ) ^ 2 ≤ (M₀ : ℝ) := by
  obtain ⟨M₀, hM⟩ := fiber_card hAx
  refine ⟨M₀, fun s => ?_⟩
  have hq := hAx.1
  set N := s.sup B.q
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.Ioo 1 (N + 1)) (g := B.q) (fun v hv => by
    have h1 := hq v
    have h2 : B.q v ≤ N := Finset.le_sup hv
    exact Finset.mem_Ioo.2 ⟨by omega, by omega⟩)]
  calc ∑ m ∈ Finset.Ioo 1 (N + 1), ∑ v ∈ s.filter (fun v => B.q v = m), 1 / (B.q v : ℝ) ^ 2
      = ∑ m ∈ Finset.Ioo 1 (N + 1), ((s.filter (fun v => B.q v = m)).card : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]]
        simp
    _ ≤ ∑ m ∈ Finset.Ioo 1 (N + 1), (M₀ : ℝ) * ((m : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hM s m) (by positivity)
    _ = M₀ * ∑ m ∈ Finset.Ioo 1 (N + 1), ((m : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ M₀ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := sum_Ioo_inv_sq_le (α := ℝ) 1 (N + 1)
        norm_num at this ⊢
        linarith
    _ = M₀ := mul_one _

lemma places_finite (hAx : B.HasBoundedNormMultiplicity) (N : ℕ) : {v : B.V | B.q v ≤ N}.Finite := by
  obtain ⟨-, M, hM⟩ := hAx
  have hU : (⋃ m ∈ Finset.range (N + 1), {p : B.P | nm p = m}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => (hM m).1
  refine (Set.Finite.preimage (f := p1) (p1_inj.injOn) hU).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range, primePowerNorm_degreeOne_eq_q]
  exact ⟨B.q v, by omega, rfl⟩

end ArtinGaloisProofs.CompactGroupHaarGrading
