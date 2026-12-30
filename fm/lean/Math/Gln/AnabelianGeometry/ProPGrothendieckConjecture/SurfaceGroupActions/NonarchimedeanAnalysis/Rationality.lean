import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.RationalityChart

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
theorem rat_of (hP : ValuesAtPlaces) (hR : FibreSeparatingPrimitiveElement) (hD : CoordinatesOverSmallField) (hC : LimitPlacesConjugate) (hT : SumsOverFibre) (hL : MeromorphicOnLineIsRational) : SubspaceFamilyIsAlgebraic := by
  intro p _ C _ _ _ _ _ hp k Ω _ _ _ _ ι t _ _ B hι ht n _ J c c0 ⟨𝒴, hin, cov⟩ ⟨H0, hout⟩
  choose! Hw hHw using fun W m => (hin W m).2
  obtain ⟨fi, β, Z, K, M, hβ⟩ := hR p C hp k Ω ι t B hι ht (H0 ⊓ 𝒴.inf Hw)
  generalize hH : H0 ⊓ 𝒴.inf Hw = H at fi hβ
  have l0 : H.toSubgroup ≤ H0.toSubgroup := show H ≤ H0 from hH ▸ inf_le_left
  have lw : ∀ W ∈ 𝒴, H.toSubgroup ≤ (Hw W).toSubgroup := fun W m => show H ≤ Hw W from hH ▸ inf_le_right.trans (Finset.inf_le m)
  obtain ⟨P1, P2, -, P4, P5, P6⟩ := hP p C hp k Ω ι t (B ∪ insert 0 Z) hι ht
  generalize hO : PlacesOffFiniteSet ι t (B ∪ insert 0 Z) = O at P4 P5 P6
  have mO : ∀ V, V ∈ O ↔ IsPlaceTrivialOnConstants k V ∧ t ∈ V ∧ vl ι t V ∉ B ∧ vl ι t V ≠ 0 ∧ vl ι t V ∉ Z := fun V => by
    rw [← hO]; simp only [PlacesOffFiniteSet, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_insert, not_or]
  have OB : O ⊆ PlacesOffFiniteSet ι t B := fun V m => ⟨((mO V).1 m).1, ((mO V).1 m).2.1, ((mO V).1 m).2.2.1⟩
  have OZ : O ⊆ PlacesOffFiniteSet ι t (B ∪ Z) := fun V m => ⟨((mO V).1 m).1, ((mO V).1 m).2.1, fun o => (Finset.mem_union.1 o).elim ((mO V).1 m).2.2.1 ((mO V).1 m).2.2.2.2⟩
  have hb : ∀ V ∈ O, β ∈ V ∧ ∀ s : Ω ≃ₐ[k⟮t⟯] Ω, vl ι β (s • V) = vl ι β V ↔ s ∈ H.toSubgroup := fun V m => ⟨(hβ V (OZ m)).1, (hβ V (OZ m)).2.2⟩
  have bK : ∀ V ∈ O, ‖vl ι β V‖ ≤ |K| * max 1 ‖vl ι t V‖ ^ M := fun V m =>
    (hβ V (OZ m)).2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have pin : ∀ W ∈ 𝒴, IsStableMatrixKernel H.toSubgroup J (O ∩ vl ι t ⁻¹' W) (Rb ι (O ∩ vl ι t ⁻¹' W)) := fun W m =>
    isStableMatrixKernel_mono (hHw W m) (lw W m) (Set.inter_subset_inter_left _ OB) (valuation_function_set_mono (Set.inter_subset_inter_left _ OB))
  have pout : IsStableMatrixKernel H.toSubgroup J (O ∩ vl ι t ⁻¹' (ball 0 ‖c‖)ᶜ) (Rb ι (O ∩ vl ι t ⁻¹' (ball 0 ‖c‖)ᶜ)) :=
    isStableMatrixKernel_mono hout l0 (Set.inter_subset_inter_left _ OB) (valuation_function_set_mono (Set.inter_subset_inter_left _ OB))
  have iv : ∀ V ∈ O, t⁻¹ ∈ V ∧ vl ι t⁻¹ V = (vl ι t V)⁻¹ := fun V m =>
    inv_mem_and_placeValue_inv (P1 V ((mO V).1 m).1) (P2 V ((mO V).1 m).1) ((mO V).1 m).2.1 ((mO V).1 m).2.2.2.1
  have c1 : Cov (fun W => IsKernelOfAnalyticMatrix (fibrewiseSumSubmodule H.toSubgroup.index O (vl ι t) (vl ι β) J) (W ∩ vl ι t '' O)) (closedBall 0 ‖c‖) := by
    have : ∀ W ∈ 𝒴, Cov (fun W => IsKernelOfAnalyticMatrix (fibrewiseSumSubmodule H.toSubgroup.index O (vl ι t) (vl ι β) J) (W ∩ vl ι t '' O)) W := fun W m => by
      refine rat_chart hP hC hT p hp t rfl _ hι ht (by simp) hO J _ β 0 (hin W m).1 hb ?_ (pin W m)
      obtain ⟨N, h⟩ := exists_norm_le_of_isClosedDiscsLessOpenDiscs (hin W m).1
      refine ⟨|K| * max 1 N ^ M, fun V o => ?_⟩
      beta_reduce
      rw [pow_zero, one_mul]
      exact (bK V o.1).trans (by gcongr; exact h _ o.2)
    choose! F hF using this
    refine ⟨𝒴.biUnion F, fun W m => ?_, fun τ m => ?_⟩
    · obtain ⟨W', a, b⟩ := Finset.mem_biUnion.1 m; exact (hF W' a).1 W b
    · obtain ⟨W', a, b⟩ := cov τ m
      obtain ⟨W, a', b'⟩ := (hF W' a).2 τ b
      exact ⟨W, Finset.mem_biUnion.2 ⟨W', a, a'⟩, b'⟩
  have c2 : Cov (fun W => IsKernelOfAnalyticMatrix (fun τ => fibrewiseSumSubmodule H.toSubgroup.index O (vl ι t) (vl ι β) J τ⁻¹) (W ∩ {τ | τ⁻¹ ∈ vl ι t '' O})) (closedBall 0 ‖c⁻¹‖) := by
    have eK : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self k t)))
      (IntermediateField.adjoin_simple_le_iff.2 (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
    have eO : PlacesOffFiniteSet ι t⁻¹ ((B ∪ insert 0 Z).image (·⁻¹)) = O := by
      have mi : ∀ x : C, x ∈ (B ∪ insert 0 Z).image (·⁻¹) ↔ x⁻¹ ∈ B ∪ insert 0 Z := fun x =>
        ⟨fun h => by obtain ⟨y, a, rfl⟩ := Finset.mem_image.1 h; rwa [inv_inv], fun h => Finset.mem_image.2 ⟨_, h, inv_inv x⟩⟩
      ext V
      refine ⟨fun ⟨a, b, d⟩ => ?_, fun m => ⟨((mO V).1 m).1, (iv V m).1, ?_⟩⟩
      · rw [mi] at d
        have := inv_mem_and_placeValue_inv (P1 V a) (P2 V a) b fun o => d (by simp [o])
        rw [inv_inv] at this
        rw [← hO]; exact ⟨a, this.1, this.2 ▸ d⟩
      · rw [mi, (iv V m).2, inv_inv]; rw [← hO] at m; exact m.2.2
    have eY : O ∩ vl ι t⁻¹ ⁻¹' closedBall 0 ‖c⁻¹‖ = O ∩ vl ι t ⁻¹' (ball 0 ‖c‖)ᶜ := by
      ext V
      refine and_congr_right fun m => ?_
      simp only [Set.mem_preimage, (iv V m).2, mem_closedBall_zero_iff, Set.mem_compl_iff, mem_ball_zero_iff, not_lt, norm_inv]
      exact inv_le_inv₀ (norm_pos_iff.2 ((mO V).1 m).2.2.2.1) (norm_pos_iff.2 c0)
    have := rat_chart hP hC hT p hp t⁻¹ eK _ hι (fun o => ht (IsAlgebraic.inv_iff.1 o)) (Finset.mem_image.2 ⟨0, by simp, inv_zero⟩) eO J _ β M
      (isClosedDiscsLessOpenDiscs_closedBall 0 (inv_ne_zero c0)) hb ⟨|K| * max 1 ‖c⁻¹‖ ^ M, fun V o => ?_⟩ (eY ▸ pout)
    · convert this using 3 with W
      · ext τ v
        simp only [rat_memJ]
        exact forall₂_congr fun V m => by rw [(iv V m).2, inv_eq_iff_eq_inv]
      · congr 1
        ext τ
        exact exists_congr fun V => and_congr_right fun m => by rw [(iv V m).2, inv_eq_iff_eq_inv]
    · have q : ‖vl ι t V‖⁻¹ ≤ ‖c⁻¹‖ := by simpa [(iv V o.1).2] using o.2
      have t0 := norm_pos_iff.2 ((mO V).1 o.1).2.2.2.1
      beta_reduce
      rw [(iv V o.1).2, norm_mul, norm_pow, norm_inv]
      refine (mul_le_mul_of_nonneg_left (bK V o.1) (by positivity)).trans ?_
      rw [mul_left_comm, ← mul_pow, mul_max_of_nonneg _ _ (by positivity), mul_one, inv_mul_cancel₀ t0.ne', max_comm]
      gcongr
  obtain ⟨Z', m, v, hv⟩ := hL p C hp _ _ _ c P6 c0 c1 c2
  obtain ⟨m', u, hu⟩ := hD p C hp k Ω ι t B hι ht n _ m β v
  refine ⟨insert 0 Z ∪ Z', m', u, fun V o => ?_⟩
  have z := o.2.2
  simp only [Finset.mem_union, Finset.mem_insert, not_or] at z
  have oO : V ∈ O := (mO V).2 ⟨o.1, o.2.1, z.1, z.2.1.1, z.2.1.2⟩
  refine ⟨(hu V o.1 o.2.1 (hb V oO).1).1, (hu V o.1 o.2.1 (hb V oO).1).2 _ ?_⟩
  rw [rat_fib (J := J) (t := vl ι t) (fun x a s => (P4 s x).2.1 a) P5 (fun x a => (hb x a).2) oO fun s a => ?_, hv _ ⟨⟨V, oO, rfl⟩, z.2.2⟩, Submodule.map_span, ← Set.range_comp]
  · rfl
  · have st : ∀ W : Set C, vl ι t V ∈ W → s • V ∈ O ∩ vl ι t ⁻¹' W := fun W w => ⟨(P4 s V).2.1 oO, by rw [Set.mem_preimage, (P4 s V).2.2.1]; exact w⟩
    by_cases w : vl ι t V ∈ ball 0 ‖c‖
    · obtain ⟨W, a', b⟩ := cov _ (ball_subset_closedBall w)
      exact submodule_le_at_smul_of_mem (pin W a') a ⟨oO, b⟩ (st W b)
    · exact submodule_le_at_smul_of_mem pout a ⟨oO, w⟩ (st _ w)
end ProPGrothendieck.SurfaceActionLimitTower.A
