import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

open ContinuousLinearMap Module
open scoped InnerProductSpace

namespace AbcNumberFields.Torelli.LatticeOperatorIdempotents

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

private lemma norm_sub_mul_self_le_quarter {α : W →L[ℂ] W} (hp : α.IsPositive)
    (hq : (1 - α).IsPositive) : ‖α - α * α‖ ≤ 1 / 4 := by
  have h0 : 0 ≤ α := nonneg_iff_isPositive.mpr hp
  have h1 : α ≤ 1 := le_def.mpr hq
  have hn : ‖α‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg α h0).mpr h1
  have hb : 0 ≤ α - α * α :=
    sub_nonneg.mpr (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one h0 hn)
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num) hb, ← sub_nonneg]
  have hs := star_mul_self_nonneg (α - (1 / 2 : ℝ) • (1 : W →L[ℂ] W))
  rw [star_sub, hp.isSelfAdjoint.star_eq, star_smul, star_one, star_trivial] at hs
  convert hs using 1
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

omit [FiniteDimensional ℂ W] in
private lemma pow_apply_mem {β : W →L[ℂ] W} {Λ : AddSubgroup W} (h : ∀ l ∈ Λ, β l ∈ Λ) (n : ℕ)
    {l : W} (hl : l ∈ Λ) : (β ^ n) l ∈ Λ := by
  induction n with
  | zero => simpa using hl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h _ ih

private lemma apply_eq_zero_of_mul_self {β : W →L[ℂ] W} (hβ : IsSelfAdjoint β) {x : W}
    (h : (β * β) x = 0) : β x = 0 := by
  have : ⟪β x, β x⟫_ℂ = 0 := by
    have hsy := hβ.isSymmetric x (β x)
    simp only [ContinuousLinearMap.coe_coe] at hsy
    rw [hsy, ← mul_apply_eq_comp, h, inner_zero_right]
  exact inner_self_eq_zero.mp this

private lemma apply_eq_zero_of_pow {β : W →L[ℂ] W} (hβ : IsSelfAdjoint β) {x : W} :
    ∀ n : ℕ, (β ^ (n + 1)) x = 0 → β x = 0
  | 0, h => by simpa using h
  | n + 1, h => by
    refine apply_eq_zero_of_pow hβ n ?_
    rw [pow_succ', mul_apply_eq_comp]
    refine apply_eq_zero_of_mul_self hβ ?_
    rwa [pow_succ', pow_succ', ← mul_assoc, mul_apply_eq_comp] at h

omit [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private lemma exists_pos_forall_eq_zero_of_norm_lt {Λ : AddSubgroup W} [DiscreteTopology Λ] :
    ∃ ε > 0, ∀ l ∈ Λ, ‖l‖ < ε → l = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set Λ)) 0 rfl
  refine ⟨ε, hε, fun l hl hn => ?_⟩
  have hm : (⟨l, hl⟩ : Λ) ∈ Metric.ball (0 : Λ) ε := by
    simpa [dist_eq_norm] using hn
  simpa using hb hm

private lemma exists_eq_starProjection {Λ : AddSubgroup W} [DiscreteTopology Λ]
    (hs : Submodule.span ℝ (Λ : Set W) = ⊤) {α : W →L[ℂ] W} (hp : α.IsPositive)
    (hq : (1 - α).IsPositive) (hl : ∀ l ∈ Λ, α l ∈ Λ) :
    ∃ K : Submodule ℂ W, α = K.starProjection := by
  have hsa : IsSelfAdjoint (α - α * α) :=
    hp.isSelfAdjoint.sub (by simpa [sq] using hp.isSelfAdjoint.pow 2)
  have hΛ : ∀ l ∈ Λ, (α - α * α) l ∈ Λ := fun l h => by
    rw [sub_apply, mul_apply_eq_comp]; exact Λ.sub_mem (hl l h) (hl _ (hl l h))
  have hn := norm_sub_mul_self_le_quarter hp hq
  obtain ⟨ε, hε, hd⟩ := exists_pos_forall_eq_zero_of_norm_lt (Λ := Λ)
  have hz : ∀ l ∈ Λ, (α - α * α) l = 0 := by
    intro l hlΛ
    have hpos : 0 < ‖l‖ + 1 := by positivity
    obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) (by norm_num : (1 / 4 : ℝ) < 1)
    refine apply_eq_zero_of_pow hsa n (hd _ (pow_apply_mem hΛ _ hlΛ) ?_)
    calc ‖((α - α * α) ^ (n + 1)) l‖ ≤ ‖(α - α * α) ^ (n + 1)‖ * ‖l‖ := le_opNorm _ _
      _ ≤ ‖α - α * α‖ ^ (n + 1) * ‖l‖ := by gcongr; exact norm_pow_le' _ n.succ_pos
      _ ≤ (1 / 4) ^ (n + 1) * ‖l‖ := by gcongr
      _ ≤ (1 / 4) ^ n * (‖l‖ + 1) :=
        mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) (by linarith)
          (norm_nonneg _) (by positivity)
      _ < ε := (lt_div_iff₀ hpos).mp hn'
  have h0 : α - α * α = 0 := by
    have : ((α - α * α : W →L[ℂ] W) : W →ₗ[ℂ] W).restrictScalars ℝ = 0 :=
      LinearMap.ext_on hs fun l hl' => by simpa using hz l hl'
    ext x
    simpa using LinearMap.congr_fun this x
  obtain ⟨K, _, hK⟩ := isStarProjection_iff_eq_starProjection.mp
    ⟨(sub_eq_zero.mp h0).symm, hp.isSelfAdjoint⟩
  exact ⟨K, hK⟩

private lemma mem_orthogonal_of_sum_eq {n : ℕ} (K : Fin n → Submodule ℂ W)
    (h : ∀ w, ∑ k, (K k).starProjection w = w) {j k : Fin n} (hjk : j ≠ k) {w : W}
    (hw : w ∈ K j) : w ∈ (K k)ᗮ := by
  have hnn : ∀ i, 0 ≤ RCLike.re ⟪(K i).starProjection w, w⟫_ℂ := fun i => by
    rw [Submodule.re_inner_starProjection_eq_normSq]; positivity
  have hsum : ∑ i, RCLike.re ⟪(K i).starProjection w, w⟫_ℂ = RCLike.re ⟪w, w⟫_ℂ := by
    rw [← map_sum, ← sum_inner, h]
  have hj : RCLike.re ⟪(K j).starProjection w, w⟫_ℂ = RCLike.re ⟪w, w⟫_ℂ := by
    rw [Submodule.starProjection_eq_self_iff.mpr hw]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, add_eq_left] at hsum
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsum k
    (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
  rw [Submodule.re_inner_starProjection_eq_normSq, sq_eq_zero_iff, norm_eq_zero] at h0
  refine (K k).starProjection_apply_eq_zero_iff.mp ?_
  rw [Submodule.starProjection_apply, h0, Submodule.coe_zero]

private lemma trace_starProjection (U : Submodule ℂ W) :
    LinearMap.trace ℂ W (U.starProjection : W →ₗ[ℂ] W) = finrank ℂ U := by
  have hi : IsIdempotentElem (U.starProjection : W →ₗ[ℂ] W) :=
    LinearMap.ext fun x => by
      simpa using DFunLike.congr_fun U.isIdempotentElem_starProjection.eq x
  rw [(LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  have hr : LinearMap.range (U.starProjection : W →ₗ[ℂ] W) = U := U.range_starProjection
  rw [(LinearEquiv.ofEq _ _ hr).finrank_eq]

private lemma isOrtho_and_sum_finrank {n : ℕ} (K : Fin n → Submodule ℂ W)
    (h : ∀ w, ∑ k, (K k).starProjection w = w) :
    (∀ k l, k ≠ l → K k ⟂ K l) ∧ ∑ k, finrank ℂ (K k) = finrank ℂ W := by
  refine ⟨fun k l hkl => Submodule.isOrtho_iff_le.mpr fun w hw =>
    mem_orthogonal_of_sum_eq K h hkl hw, ?_⟩
  have hs : ∑ k, ((K k).starProjection : W →ₗ[ℂ] W) = LinearMap.id := by
    ext w
    simpa using h w
  have ht := congrArg (LinearMap.trace ℂ W) hs
  rw [map_sum, LinearMap.trace_id] at ht
  simp_rw [trace_starProjection] at ht
  exact_mod_cast ht

end AbcNumberFields.Torelli.LatticeOperatorIdempotents

namespace AbcNumberFields.Torelli

theorem orthogonalIdempotentLemmas_holds : OrthogonalIdempotentLemmasOf := by
  intro _
  exact ⟨LatticeOperatorIdempotents.exists_eq_starProjection, LatticeOperatorIdempotents.isOrtho_and_sum_finrank⟩

end AbcNumberFields.Torelli
