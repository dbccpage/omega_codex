import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.PowerBasisSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.ClosedSpan

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

theorem norm_coeff_le_of_isOrthonormalOver {CC : Type} [NormedField CC] {C : Subfield CC} {m : Set CC} (h : isOrthonormalOver C m)
    (t : Finset m) (la : m → CC) (hla : ∀ e ∈ t, la e ∈ C) (e : m) (he : e ∈ t) :
    ‖la e‖ ≤ ‖∑ e' ∈ t, la e' * (e' : CC)‖ := by
  classical
  have := h.2 (t.map (Function.Embedding.subtype _))
    (fun z => if hz : z ∈ m then la ⟨z, hz⟩ else 0)
    (fun z hz => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hz)
      exact a.2)
    (fun z hz => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hz
      simpa using hla a ha) e (Finset.mem_map.2 ⟨e, he, rfl⟩)
  simpa [Finset.sum_map] using this

theorem completed_extension_is_cZero : CompletedExtensionIsCZero := by
  classical
  intro p _ CC _ _ _ _ _ S A
  obtain ⟨m, hmH, hon, hcl⟩ := exists_orthonormal_basis_FF0_subset_unramifiedGaussField A
  obtain ⟨M, hM, hanti⟩ := exists_norm_coeff_le_mul_norm_sum_pow S
  let b : m × Fin S.F.natDegree → CC := fun j => (j.1 : CC) * S.x ^ (j.2 : ℕ)
  have hxH : S.x ∈ A.H := by rw [A.H_eq]; exact Subfield.subset_closure (Or.inr rfl)
  have hbH : ∀ j, b j ∈ A.H := fun j =>
    A.H.mul_mem (H00_le A (hmH j.1.2)) (A.H.pow_mem hxH _)
  have hb1 : ∀ j, ‖b j‖ ≤ 1 := fun j => by
    simp only [b, norm_mul, norm_pow]
    exact mul_le_one₀ (hon.1 _ j.1.2) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (norm_x_le_one S))
  have hC0 : S.C' ≤ S.FF0 := C'_le_FF0 S
  have horth : orthonormalUpToConstant S.C' b M := by
    refine ⟨hb1, fun s la hla j hj => ?_⟩
    set la' : m × Fin S.F.natDegree → CC := fun j => if j ∈ s then la j else 0 with hla'
    have hmem : ∀ j, la' j ∈ S.C' := fun j => by
      simp only [hla']; split_ifs with h; exacts [hla j h, S.C'.zero_mem]
    have e1 : ∑ j ∈ s, la j * b j =
        ∑ k, (∑ e ∈ s.image Prod.fst, la' (e, k) * (e : CC)) * S.x ^ (k : ℕ) := by
      have e2 : ∑ j ∈ s, la j * b j = ∑ j ∈ s.image Prod.fst ×ˢ Finset.univ, la' j * b j := by
        rw [← Finset.sum_subset (s₁ := s) (fun j hj => Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ hj, Finset.mem_univ _⟩) (fun j _ hj => by simp [hla', hj])]
        exact Finset.sum_congr rfl fun j hj => by simp [hla', hj]
      rw [e2, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by simp only [b]; ring
    rw [e1]
    refine le_trans ?_ (hanti _ (fun k => S.FF0.sum_mem fun e _ =>
      S.FF0.mul_mem (hC0 (hmem _)) (H00_le0 A (hmH e.2))) j.2)
    have := norm_coeff_le_of_isOrthonormalOver hon (s.image Prod.fst) (fun e => la' (e, j.2)) (fun e _ => hmem _) j.1
      (Finset.mem_image_of_mem _ hj)
    simpa [hla', hj] using this
  have hFF : ∀ f ∈ S.FF, f ∈ closure (finiteCombinations S.C' b) := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := exists_eq_sum_mul_pow_of_mem_FF S f hf
    have h1 : ∑ l, c l * S.x ^ (l : ℕ) ∈
        (Submodule.span S.C' (Set.range b)).topologicalClosure := by
      refine Submodule.sum_mem _ fun l _ => ?_
      refine map_mem_closure (f := fun z : CC => z * S.x ^ (l : ℕ)) (continuous_mul_right _)
        (hcl (hc l)) fun z hz => ?_
      induction hz using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span ⟨(⟨z, hz⟩, l), rfl⟩
      | zero => simp
      | add z w _ _ h1 h2 => simp only [add_mul]; exact Submodule.add_mem _ h1 h2
      | smul a z _ h1 => simp only [smul_mul_assoc]; exact Submodule.smul_mem _ a h1
    refine closure_mono (fun z hz => ?_) h1
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
    exact ⟨a.support, fun i => (a i : CC), fun i _ => (a i).2, rfl⟩
  have hex := fun f hf => completionCoordinates_thm CC S.C' S.C'_closed _ b M horth f (hFF f hf)
  choose! co h1 h2 h3 h4 h5 using hex
  refine ⟨_, b, fun i f => co f i, max M 1, fun i => ⟨hbH i, (hb1 i).trans (le_max_right _ _)⟩,
    fun f hf => ⟨fun i => ⟨h1 f hf i, (h2 f hf i).trans ?_⟩, h4 f hf, h3 f hf⟩,
    fun f la hla hs i => ?_⟩
  · gcongr; exact le_max_left _ _
  · have hf : f ∈ S.FF := (isClosed_FF S).mem_of_tendsto hs
      (Filter.Eventually.of_forall fun s => S.FF.sum_mem fun j _ =>
        S.FF.mul_mem (constants_mem_FF S _ (hla j)) (A.H_le (hbH j)))
    exact congrFun (h5 f hf la hla hs) i

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
