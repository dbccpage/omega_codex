import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.CasimirTensor
set_option autoImplicit false
open Matrix NormedSpace
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

structure IsLie (X : OddComplexMatrix n) : Prop where
  skew : Xᴴ = -X
  symp : DegenerateAlternatingMatrix n * (-X) = Xᵀ * DegenerateAlternatingMatrix n
  fix : X * single 0 0 (1 : ℂ) = 0

lemma isLie_casimirBasis (a : SymplecticCasimirIndex n) : IsLie (SymplecticCasimirGenerator a) where
  skew := by
    ext i j; rw [conjTranspose_apply, Matrix.neg_apply, ← conj_casimirBasis_apply a i j]; rfl
  symp := by
    ext i j; simp only [mul_apply, transpose_apply, Matrix.neg_apply]; exact casimirBasis_symplectic a i j
  fix := by
    ext i j; simp only [mul_apply, single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h
    · rw [← h.1, casimirBasis_apply_zero]; simp
    · exact mul_zero _

lemma IsLie.smul {X : OddComplexMatrix n} (hX : IsLie X) (t : ℝ) : IsLie (t • X) where
  skew := by rw [conjTranspose_smul, hX.skew, star_trivial, smul_neg]
  symp := by rw [transpose_smul, Matrix.smul_mul, ← hX.symp, ← Matrix.mul_smul, smul_neg]
  fix := by rw [smul_mul_assoc, hX.fix, smul_zero]

lemma mem_compactSymplecticGroup (g : OddUnitaryGroup n) (h1 : g.valᵀ * DegenerateAlternatingMatrix n * g.val = DegenerateAlternatingMatrix n) (h2 : g.val *ᵥ Pi.single 0 1 = Pi.single 0 1) :
    g ∈ grp n False := by
  simp [grp]; exact ⟨h1, by simpa using h2⟩

lemma compactSymplecticGroup_preserves_form (g : grp n False) : g.val.valᵀ * DegenerateAlternatingMatrix n * g.val.val = DegenerateAlternatingMatrix n := by
  have h := g.2; simp [grp] at h; exact h.1

lemma compactSymplecticGroup_mulVec_single_zero (g : grp n False) : g.val.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  have h := g.2; simp [grp] at h; simpa using h.2

def ex (X : OddComplexMatrix n) (t : ℝ) : OddComplexMatrix n := exp (t • X)

set_option backward.isDefEq.respectTransparency false in
lemma semiconj_exp {J A B : OddComplexMatrix n} (h : J * A = B * J) : J * exp A = exp B * J := by
  open scoped Matrix.Norms.Operator in exact SemiconjBy.exp_right h

lemma ex_unitary {X : OddComplexMatrix n} (hX : IsLie X) (t : ℝ) : ex X t ∈ unitaryGroup (Fin (2 * n + 1)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  unfold ex
  rw [← Matrix.exp_conjTranspose, (hX.smul t).skew, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_right,
    add_neg_cancel, exp_zero]

lemma ex_symp {X : OddComplexMatrix n} (hX : IsLie X) (t : ℝ) : (ex X t)ᵀ * DegenerateAlternatingMatrix n * ex X t = DegenerateAlternatingMatrix n := by
  have hY := hX.smul t
  have h2 := semiconj_exp hY.symp
  unfold ex
  rw [← Matrix.exp_transpose, ← h2, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_left,
    neg_add_cancel, exp_zero, Matrix.mul_one]

lemma single_e0 : (single 0 0 (1 : ℂ) : OddComplexMatrix n) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  ext i; by_cases h : i = 0
  · subst h; simp [mulVec, dotProduct, single_apply, Pi.single_apply]
  · simp [mulVec, dotProduct, Pi.single_apply, h, Ne.symm h]

lemma ex_fix {X : OddComplexMatrix n} (hX : IsLie X) (t : ℝ) : ex X t *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  have hY := hX.smul t
  have h2 := semiconj_exp (J := (single 0 0 (1 : ℂ) : OddComplexMatrix n)) (A := 0) (B := t • X) (by rw [Matrix.mul_zero, hY.fix])
  rw [exp_zero, Matrix.mul_one] at h2
  calc ex X t *ᵥ Pi.single 0 1 = ex X t *ᵥ ((single 0 0 1 : OddComplexMatrix n) *ᵥ Pi.single 0 1) := by rw [single_e0]
    _ = (ex X t * single 0 0 1) *ᵥ Pi.single 0 1 := by rw [mulVec_mulVec]
    _ = _ := by unfold ex; rw [← h2, single_e0]

def eg {X : OddComplexMatrix n} (hX : IsLie X) (t : ℝ) : grp n False :=
  ⟨⟨ex X t, ex_unitary hX t⟩, mem_compactSymplecticGroup _ (ex_symp hX t) (ex_fix hX t)⟩

lemma oneParameterSubgroup_val {X : OddComplexMatrix n} (hX : IsLie X) (t : ℝ) : (eg hX t).val.val = ex X t := rfl

lemma ex_add (X : OddComplexMatrix n) (s t : ℝ) : ex X (s + t) = ex X s * ex X t := by
  unfold ex; rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl X).smul_left s).smul_right t

lemma eg_add_eq_mul {X : OddComplexMatrix n} (hX : IsLie X) (s t : ℝ) : eg hX (s + t) = eg hX s * eg hX t := by
  apply Subtype.ext; apply Subtype.ext; simp only [oneParameterSubgroup_val, Subgroup.coe_mul, Submonoid.coe_mul]
  exact ex_add X s t

lemma ex_zero (X : OddComplexMatrix n) : ex X 0 = 1 := by unfold ex; rw [zero_smul, exp_zero]

set_option backward.isDefEq.respectTransparency false in
lemma continuous_ex (X : OddComplexMatrix n) : Continuous (ex X) := by
  open scoped Matrix.Norms.Operator in
  exact exp_continuous.comp (continuous_id.smul continuous_const)

lemma continuous_oneParameterSubgroup {X : OddComplexMatrix n} (hX : IsLie X) : Continuous (eg hX) :=
  Continuous.subtype_mk (Continuous.subtype_mk (continuous_ex X) _) _

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_tr (X A g : OddComplexMatrix n) (m : ℕ) :
    HasDerivAt (fun t : ℝ => trace (A * (ex X t * g) ^ m))
      (∑ k ∈ Finset.range m, trace (A * (g ^ k * (X * g) * g ^ (m - 1 - k)))) 0 := by
  open scoped Matrix.Norms.Operator in
  have h0 : HasDerivAt (fun t : ℝ => ex X t) X 0 := by
    have := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (0 : ℝ)
    simpa [ex] using this
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt (fun t : ℝ => ex X t * g) (X * g) 0 := h0.mul_const g
  open scoped Matrix.Norms.Operator in
  have hm : ∀ m : ℕ, HasDerivAt (fun t : ℝ => (ex X t * g) ^ m)
      (∑ k ∈ Finset.range m, g ^ k * (X * g) * g ^ (m - 1 - k)) 0 := by
    intro m; induction m with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : OddComplexMatrix n)
    | succ m ih =>
      have e1 : (fun t : ℝ => (ex X t * g) ^ (m + 1)) = fun t => (ex X t * g) ^ m * (ex X t * g) :=
        funext fun t => pow_succ _ _
      rw [e1]
      refine (ih.mul h1).congr_deriv ?_
      rw [ex_zero, Matrix.one_mul, Finset.sum_range_succ, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < m := Finset.mem_range.1 hk
        rw [Matrix.mul_assoc, ← pow_succ, show m + 1 - 1 - k = m - 1 - k + 1 by omega]
      · rw [show m + 1 - 1 - m = 0 by omega, pow_zero, Matrix.mul_one]
  open scoped Matrix.Norms.Operator in
  have hA := (hm m).const_mul A
  open scoped Matrix.Norms.Operator in
  let L : OddComplexMatrix n →L[ℝ] ℂ := ((traceLinearMap (Fin (2 * n + 1)) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  open scoped Matrix.Norms.Operator in
  have := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA
  have e2 : (⇑L ∘ fun t : ℝ => A * (ex X t * g) ^ m) = fun t => trace (A * (ex X t * g) ^ m) := rfl
  rw [e2] at this
  refine this.congr_deriv ?_
  show trace (A * ∑ k ∈ Finset.range m, g ^ k * (X * g) * g ^ (m - 1 - k)) = _
  rw [Finset.mul_sum, trace_sum]

end ArtinGaloisProofs.SymplecticWeylMoments
