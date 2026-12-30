import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.WeightSpaces

open Matrix Function Complex Module
open scoped Classical ComplexOrder

noncomputable section
namespace GeneralLinearForms.Unique.CompactLieGroupWeights
attribute [local instance 100] LieRing.ofAssociativeRing

section
open scoped Matrix.Norms.L2Operator Nat
variable {d : ℕ}
theorem hasSum_exp (M : Mat d) (v : Fin d → ℂ) : HasSum (fun n => (n !⁻¹ : ℂ) • (M ^ n *ᵥ v)) (NormedSpace.exp M *ᵥ v) := by
  have := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map (mulVec.addMonoidHomLeft v) (continuous_id.matrix_mulVec continuous_const)
  convert this using 2 with n
  exacts [(smul_mulVec _ _ _).symm, rfl]
theorem exp_mulVec {M : Mat d} {v : Fin d → ℂ} {c : ℂ} (h : M *ᵥ v = c • v) : NormedSpace.exp M *ᵥ v = exp c • v := by
  have p : ∀ n : ℕ, M ^ n *ᵥ v = c ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  refine (hasSum_exp M v).unique ?_
  rw [Complex.exp_eq_exp_ℂ]
  simpa only [p, smul_assoc] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
theorem exp_mulVec_mem {M : Mat d} {U : Submodule ℂ (Fin d → ℂ)} (h : ∀ x ∈ U, M *ᵥ x ∈ U) {v} (m : v ∈ U) : NormedSpace.exp M *ᵥ v ∈ U := by
  have p : ∀ n : ℕ, M ^ n *ᵥ v ∈ U := fun n => by
    induction n with
    | zero => simpa using m
    | succ n ih => rw [pow_succ', ← mulVec_mulVec]; exact h _ ih
  rw [← (hasSum_exp M v).tsum_eq]
  exact tsum_mem U.closed_of_finiteDimensional fun n => U.smul_mem _ (p n)
end

variable {d r : ℕ} {T : RealCoordinateSpace₂ r → Mat d}
theorem internal (h : Toral T) : DirectSum.IsInternal (sp T) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_ws_of_commute _ (comm_lin h)) (top_le_iff.1 ?_)
  obtain ⟨l, e, a, k, -, s⟩ := exists_orthonormal_weightVectors_complement h (D := ⊥) (N := ⊤) le_top (by simp) (by simp)
  refine s.trans (sup_le bot_le (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (a i) (k i).2.1
theorem fin_wt (h : Toral T) : {μ | sp T μ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep (internal h).submodule_iSupIndep
theorem maps {M : Mat d} (c : ∀ Z, Commute M (T Z)) (μ) : Set.MapsTo (toLin' M) (sp T μ) (sp T μ) := fun v m => mem_weightSpace_iff_forall.2 fun Z => by
  rw [toLin'_apply, mulVec_mulVec, ← (c Z).eq, ← mulVec_mulVec, mem_weightSpace_iff_forall.1 m, mulVec_smul]
def ptr {M : Mat d} (c : ∀ Z, Commute M (T Z)) (μ : RealWeightSpace r) : ℂ := LinearMap.trace ℂ (sp T μ) ((toLin' M).restrict (maps c μ))
theorem ptr_mul_of_mulVec_eq_smul {M N : Mat d} (c : ∀ Z, Commute M (T Z)) (c' : ∀ Z, Commute (M * N) (T Z)) {μ} {κ : ℂ} (h : ∀ v ∈ sp T μ, N *ᵥ v = κ • v) :
    ptr c' μ = ptr c μ * κ := by
  rw [ptr, ptr, mul_comm _ κ, ← smul_eq_mul κ, ← map_smul]
  refine congrArg _ (LinearMap.ext fun v => Subtype.ext ?_)
  show (M * N) *ᵥ v.1 = κ • M *ᵥ v.1
  rw [← mulVec_mulVec, h _ v.2, mulVec_smul]
theorem trace_weightSpace_of_scalar {M : Mat d} (c : ∀ Z, Commute M (T Z)) {μ} {κ : ℂ} (h : ∀ v ∈ sp T μ, M *ᵥ v = κ • v) : ptr c μ = κ * finrank ℂ (sp T μ) := by
  rw [ptr, ← LinearMap.trace_id, ← smul_eq_mul, ← map_smul]
  exact congrArg _ (LinearMap.ext fun v => Subtype.ext (h _ v.2))
theorem support_ptr_subset {M : Mat d} (c : ∀ Z, Commute M (T Z)) : support (ptr c) ⊆ {μ | sp T μ ≠ ⊥} := fun μ n e => n (by
  rw [trace_weightSpace_of_scalar c (κ := 0) fun v m => by rw [e] at m; simp [show v = 0 from m], zero_mul])
theorem trace_eq (h : Toral T) {M : Mat d} (c : ∀ Z, Commute M (T Z)) : M.trace = ∑ μ ∈ (fin_wt h).toFinset, ptr c μ := by
  rw [← trace_toLin'_eq]; exact LinearMap.trace_eq_sum_trace_restrict' (internal h) (fin_wt h) (maps c)

theorem indep_exp (r : ℕ) : LinearIndependent ℂ (fun (μ : RealWeightSpace r) (Z : RealCoordinateSpace₂ r) => exp (μ Z * I)) := by
  let χ (μ : RealWeightSpace r) : Multiplicative (RealCoordinateSpace₂ r) →* ℂ := ⟨⟨fun Z => exp (μ Z.toAdd * I), by simp⟩, fun a b => by simp [add_mul, exp_add]⟩
  refine (linearIndependent_monoidHom (Multiplicative (RealCoordinateSpace₂ r)) ℂ).comp χ fun μ ν e => LinearMap.ext fun Z => by_contra fun n => ?_
  have n' : (μ Z : ℂ) - ν Z ≠ 0 := sub_ne_zero.2 (ofReal_injective.ne n)
  have k : exp (μ ((Real.pi / (μ Z - ν Z)) • Z) * I) = exp (ν ((Real.pi / (μ Z - ν Z)) • Z) * I) := DFunLike.congr_fun e (.ofAdd _)
  rw [exp_eq_exp_iff_exp_sub_eq_one, show _ - _ = Real.pi * I by simp only [map_smul, smul_eq_mul]; push_cast; field_simp, exp_pi_mul_I] at k
  norm_num at k

end CompactLieGroupWeights
open CompactLieGroupWeights
theorem s_wt : St_wt := by
  refine fun r => ⟨indep_exp r, fun d T h => ⟨internal h, fun Z Z' => ?_, fun M c => ⟨.ofSupportFinite _ ((fin_wt h).subset (support_ptr_subset c)), fun Z => ?_, fun μ κ => trace_weightSpace_of_scalar c⟩⟩⟩
  · rw [trace_eq h fun W => ((h.2 Z).2 W).mul_left ((h.2 Z').2 W), finsum_eq_sum_of_support_subset (s := (fin_wt h).toFinset)]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [ptr_mul_of_mulVec_eq_smul (h.2 Z).2 _ fun v m => mem_weightSpace_iff_forall.1 m Z', trace_weightSpace_of_scalar _ fun v m => mem_weightSpace_iff_forall.1 m Z]; ring
    · intro μ n
      simp only [Set.Finite.coe_toFinset]
      exact fun e => n (by simp [e])
  · rw [trace_eq h fun W => (c W).mul_left (((h.2 Z).2 W).smul_left I).exp_left, Finsupp.sum_of_support_subset (s := (fin_wt h).toFinset)]
    · refine Finset.sum_congr rfl fun μ _ => ptr_mul_of_mulVec_eq_smul c _ fun v m => exp_mulVec ?_
      rw [smul_mulVec, mem_weightSpace_iff_forall.1 m, smul_smul, mul_comm]
    · exact fun μ m => (Set.Finite.mem_toFinset _).2 (support_ptr_subset c (Finsupp.mem_support_iff.1 m))
    · simp

end GeneralLinearForms.Unique
