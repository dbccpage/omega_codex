import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.AlexanderSpanierSubdivision
set_option autoImplicit false
noncomputable section
open Classical

namespace ArtinGaloisProofs.SubdivisionMesh
open ArtinGalois.FineTriangulation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma bary_close {k : ℕ} (t : Fin (k + 1) → V) (D : ℝ) (h : ∀ i j, ‖t i - t j‖ ≤ D)
    (v : V) (hv : v ∈ convexHull ℝ (Set.range t)) : ‖bary t - v‖ ≤ (k : ℝ) / (k + 1) * D := by
  have hsub : Set.range t ⊆ Metric.closedBall (bary t) ((k : ℝ) / (k + 1) * D) := by
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have he : bary t - t i = ((k : ℝ) + 1)⁻¹ • ∑ j, (t j - t i) := by
      unfold bary
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ (k + 1) (t i), smul_smul, Nat.cast_succ,
        inv_mul_cancel₀ hpos.ne', one_smul]
    have hb : ‖∑ j, (t j - t i)‖ ≤ (k : ℝ) * D := by
      rw [Fin.sum_univ_succAbove _ i, sub_self, zero_add]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h _ _).trans (le_of_eq ?_))
      simp
    rw [he, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, inv_mul_eq_div]
    gcongr
  have := convexHull_min hsub (convex_closedBall _ _) hv
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at this

lemma bary_mem {k : ℕ} (t : Fin (k + 1) → V) : bary t ∈ convexHull ℝ (Set.range t) := by
  unfold bary
  rw [Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => by positivity) ?_
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  simp
  field_simp

lemma mesh : ∀ (k : ℕ) (t : Fin (k + 1) → V) (D : ℝ), (∀ i j, ‖t i - t j‖ ≤ D) →
    ∀ s ∈ (sdS k t).support,
      (∀ i, s i ∈ convexHull ℝ (Set.range t)) ∧ ∀ i j, ‖s i - s j‖ ≤ (k : ℝ) / (k + 1) * D := by
  intro k
  induction k with
  | zero =>
    intro t D h s hs
    rw [sdS] at hs
    obtain rfl : s = t := Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
    refine ⟨fun i => subset_convexHull ℝ _ (Set.mem_range_self i), fun i j => ?_⟩
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp
  | succ k ih =>
    intro t D h s hs
    rw [sdS] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hu)
    obtain ⟨hH, hM⟩ := ih (t ∘ m.succAbove) D (fun i j => h _ _) u (Finsupp.support_smul hm)
    have hH' : ∀ i, u i ∈ convexHull ℝ (Set.range t) :=
      fun i => convexHull_mono (Set.range_comp_subset_range _ _) (hH i)
    have hD : 0 ≤ D := (norm_nonneg _).trans (h 0 0)
    have hfac : (k : ℝ) / (k + 1) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    constructor
    · refine Fin.cases ?_ (fun i => ?_)
      · simpa using bary_mem t
      · simpa using hH' i
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rw [sub_self, norm_zero]; positivity
        | succ j =>
          rw [Fin.cons_zero, Fin.cons_succ]
          exact bary_close t D h _ (hH' j)
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [Fin.cons_zero, Fin.cons_succ, norm_sub_rev]
          exact bary_close t D h _ (hH' i)
        | succ j =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact (hM i j).trans (mul_le_mul_of_nonneg_right hfac hD)

end ArtinGaloisProofs.SubdivisionMesh

theorem ArtinGalois.FineTriangulation.sdMesh_holds : ArtinGalois.FineTriangulation.SdMesh := by
  unfold ArtinGalois.FineTriangulation.SdMesh
  intro V _ _ k t D h s hs
  exact (ArtinGaloisProofs.SubdivisionMesh.mesh k t D h s hs).2
