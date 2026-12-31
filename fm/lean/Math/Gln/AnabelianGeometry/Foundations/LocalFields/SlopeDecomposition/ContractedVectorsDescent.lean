import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.SemilinearIterates
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem iterate_addMonoidHom_sum {V μ : Type} [AddCommGroup V] (φ : V →+ V) (s : Finset μ) (f : μ → V) (n : ℕ) :
    φ^[n] (∑ j ∈ s, f j) = ∑ j ∈ s, φ^[n] (f j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

omit [DecidableEq ι] [DecidableEq κ] in
theorem norm_semilinearMulVec_iterate_mulVec_le (hs : ∀ x, ‖si x‖ = ‖x‖) (A : Matrix ι ι K) (Y : Matrix ι κ K) (y : κ → K) (n : ℕ) :
    ‖(semilinearMulVec si A)^[n] (Y *ᵥ y)‖ ≤ ∑ k, ‖y‖ * ‖(semilinearMulVec si A)^[n] (Y.col k)‖ := by
  have : Y *ᵥ y = ∑ k, y k • Y.col k := by
    funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [this, iterate_addMonoidHom_sum]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [iterate_smul_of_semilinear _ (semilinearMulVec_smul₂ A), norm_smul, norm_iterate_eq hs]
  gcongr; exact norm_le_pi_norm _ _

omit [DecidableEq ι] in
theorem exists_mul_map_add_eq_mul [IsUltrametricDist K] [CompleteSpace K] (hs : ∀ x, ‖si x‖ = ‖x‖)
    (A : Matrix ι ι K) (B : Matrix ι κ K) {C : Matrix κ κ K} (hC : IsUnit C)
    (hA : ∀ v, Tendsto (fun n => (semilinearMulVec si A)^[n] v) atTop (nhds 0))
    {c : ℝ} (H : ∀ j y, ‖y‖ ≤ c * ‖(semilinearMulVec si C)^[j] y‖) : ∃ X : Matrix ι κ K, A * X.map si + B = X * C := by
  have ci : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hC)
  have sc : Continuous si := (AddMonoidHomClass.isometry_of_norm si hs).continuous
  let T : Matrix ι κ K →+ Matrix ι κ K := AddMonoidHom.mk' (fun X => A * X.map si * C⁻¹) fun X Y => by
    rw [Matrix.map_add _ (map_add si), Matrix.mul_add, Matrix.add_mul]
  have Ta : ∀ X, T X = A * X.map si * C⁻¹ := fun _ => rfl
  have Tc : Continuous T :=
    (continuous_const.matrix_mul (continuous_id.matrix_map sc)).matrix_mul continuous_const
  have it : ∀ Y n y, T^[n] Y *ᵥ (semilinearMulVec si C)^[n] y = (semilinearMulVec si A)^[n] (Y *ᵥ y) := fun Y n y => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [← ih, Ta, semilinearMulVec_eq, semilinearMulVec_eq, map_mulVec_eq_map_mulVec_map₂, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, ci, Matrix.mul_one]
  have sm : Summable fun n => T^[n] (B * C⁻¹) := Pi.summable.2 fun i => Pi.summable.2 fun j => by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (a := fun n => ∑ k, (c * ‖(Pi.single j 1 : κ → K)‖) *
      ‖(semilinearMulVec si A)^[n] ((B * C⁻¹).col k)‖) (fun n => ?_) ?_
    · obtain ⟨y, hy⟩ := ((semilinearMulVec_bijective_of_isUnit (si := si) hC).iterate n).2 (Pi.single j 1)
      have e := it (B * C⁻¹) n y
      rw [hy, Matrix.mulVec_single_one] at e
      refine (norm_le_pi_norm ((T^[n] (B * C⁻¹)).col j) i).trans ?_
      rw [e, ← hy]
      refine (norm_semilinearMulVec_iterate_mulVec_le hs _ _ _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      gcongr; exact H n y
    · simpa using tendsto_finsetSum Finset.univ fun k _ =>
        (hA ((B * C⁻¹).col k)).norm.const_mul (c * ‖(Pi.single j 1 : κ → K)‖)
  refine ⟨∑' n, T^[n] (B * C⁻¹), ?_⟩
  have e := sm.tsum_eq_zero_add
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at e
  rw [← sm.map_tsum T Tc] at e
  conv_rhs => rw [e, Ta, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ci]
  simp [add_comm]

omit [DecidableEq ι] in
theorem tendsto_semilinearMulVec_iterate_descent (hs : ∀ x, ‖si x‖ = ‖x‖) (k : Subfield K) (hk : ∀ x, si x ∈ k ↔ x ∈ k)
    [CompleteSpace K] (hc : IsClosed (k : Set K)) (nt : ∃ x ∈ k, 1 < ‖x‖) (G : Matrix ι ι K)
    (hG : ∀ i j, G i j ∈ k) (t : K) (ht : si t = t) (la : K →ₗ[k] k) (v : ι → K)
    (h : Tendsto (fun n => (semilinearMulVec si (t • G))^[n] v) atTop (nhds 0)) :
    Tendsto (fun n => (semilinearMulVec si (t • G))^[n] fun i => (la (v i) : K)) atTop (nhds 0) := by
  let _ : NontriviallyNormedField k := { non_trivial := by obtain ⟨x, a, b⟩ := nt; exact ⟨⟨x, a⟩, b⟩ }
  have : CompleteSpace k := hc.completeSpace_coe
  let _ : NormedSpace k K := ⟨fun a b => norm_mul_le (a : K) b⟩
  have ex : ∀ n, ∃ H : Matrix ι ι k, ∀ w i,
      (semilinearMulVec si (t • G))^[n] w i = t ^ n * si^[n] (∑ j, H i j • w j) := fun n => by
    induction n with
    | zero => exact ⟨1, fun w i => by simp [Matrix.one_apply]⟩
    | succ n ih =>
      obtain ⟨H, hH⟩ := ih
      have : ∀ m (x : K), x ∈ k → ∃ y : k, si^[m] y = x := fun m => by
        induction m with
        | zero => exact fun x hx => ⟨⟨x, hx⟩, rfl⟩
        | succ m ih =>
          intro x hx
          obtain ⟨x, rfl⟩ := si.surjective x
          obtain ⟨y, rfl⟩ := ih x ((hk x).1 hx)
          exact ⟨y, Function.iterate_succ_apply' _ _ _⟩
      choose g hg using fun i j => this (n + 1) _ (hG i j)
      refine ⟨Matrix.of g * H, fun w i => ?_⟩
      have : ∑ j, (Matrix.of g * H) i j • w j = ∑ a, (g i a : K) * ∑ j, H a j • w j := by
        simp only [Matrix.mul_apply, Finset.sum_smul, Finset.mul_sum, mul_smul]
        rw [Finset.sum_comm]; rfl
      rw [this, iterate_map_finset_sum, Function.iterate_succ_apply', semilinearMulVec_eq, Finset.mul_sum, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [iterate_map_mul, hg, hH, map_mul, map_pow, ht, Function.iterate_succ_apply', Matrix.smul_apply,
        smul_eq_mul]
      ring
  let E := Submodule.span k (Set.range v)
  have : FiniteDimensional k E := FiniteDimensional.span_of_finite k (Set.finite_range v)
  let u := LinearMap.toContinuousLinearMap (la ∘ₗ E.subtype)
  refine squeeze_zero_norm (fun n => ?_) (by simpa using h.norm.const_mul ‖u‖)
  obtain ⟨H, hH⟩ := ex n
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ?_
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg _))
  rw [hH, hH, norm_mul, norm_mul, norm_iterate_eq hs, norm_iterate_eq hs, mul_left_comm]
  gcongr
  have := u.le_opNorm ⟨∑ j, H i j • v j, E.sum_mem fun j _ => E.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  refine le_of_eq_of_le ?_ this
  change _ = ‖(la (∑ j, H i j • v j) : K)‖
  simp only [map_sum, map_smul]
  simp [Subfield.smul_def]

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
