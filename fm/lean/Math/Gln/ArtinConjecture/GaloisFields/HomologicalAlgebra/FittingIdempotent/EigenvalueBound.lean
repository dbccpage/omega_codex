import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.InjectiveChainMap
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompleteRingCompactness
open ArtinGalois.Fam

variable {K : Type} [NormedField K] [IsUltrametricDist K] {rk : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) K}

theorem det_eq_zero_of_ev {u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K} (hu : IsCM d d u) (i : ℕ) (μ : K)
    (x : MatrixComplexCohomology d i) (hx0 : x ≠ 0) (hx : cohomologyMapOfChainMap hu i x = μ • x) : (u i - μ • (1 : Matrix _ _ K)).det = 0 := by
  by_contra hdet
  set T := u i - μ • (1 : Matrix _ _ K) with hTdef
  have hTinj : Function.Injective T.mulVecLin := by
    intro v w hvw
    by_contra hne
    apply hdet
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v - w, sub_ne_zero.mpr hne, ?_⟩
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hvw
  have hTv : ∀ v, T *ᵥ v = u i *ᵥ v - μ • v := fun v => by
    rw [hTdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hW : ∀ v ∈ Bd d i, T.mulVecLin v ∈ Bd d i := by
    intro v hv
    cases i with
    | zero =>
      simp only [Bd, Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
    | succ k =>
      simp only [Bd, LinearMap.mem_range, Matrix.mulVecLin_apply] at hv ⊢
      obtain ⟨z, rfl⟩ := hv
      refine ⟨(u k - μ • (1 : Matrix _ _ K)) *ᵥ z, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hTdef, Matrix.mul_sub, Matrix.sub_mul, hu k,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  let f : Bd d i →ₗ[K] Bd d i := T.mulVecLin.restrict hW
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hTinj
    have := congrArg Subtype.val hab
    simpa [f] using this
  have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [cohomologyMap_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hx
  have hTy : T *ᵥ y ∈ Bd d i := by
    rw [hTv]
    simpa [Submodule.mem_comap] using hx
  obtain ⟨⟨w, hw⟩, hfw⟩ := hfsurj ⟨T *ᵥ y, hTy⟩
  have hwy : w = y := hTinj (by simpa [f] using congrArg Subtype.val hfw)
  apply hx0
  rw [Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.mem_comap, Submodule.coe_subtype]
  rw [← hwy]; exact hw

theorem ev_bound {u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K} (hu : IsCM d d u) (i : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ a b, ‖u i a b‖ ≤ r) (μ : K) (x : MatrixComplexCohomology d i) (hx0 : x ≠ 0) (hx : cohomologyMapOfChainMap hu i x = μ • x) : ‖μ‖ ≤ r := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (det_eq_zero_of_ev hu i μ x hx0 hx)
  have hv' : u i *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv
  have hne : Nonempty (Fin (rk i)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv0 (funext fun a => (IsEmpty.false a).elim)
  obtain ⟨b, hb⟩ := Finite.exists_max fun c => ‖v c‖
  have hvb : 0 < ‖v b‖ := by
    by_contra h
    push_neg at h
    exact hv0 (funext fun c => norm_le_zero_iff.mp ((hb c).trans h))
  have key : ‖μ‖ * ‖v b‖ ≤ r * ‖v b‖ := by
    have e : μ * v b = ∑ c, u i b c * v c := by
      have := congrFun hv' b
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    rw [← norm_mul, e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr0 hvb.le) fun c _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hr b c) (hb c) (norm_nonneg _) hr0
  exact le_of_mul_le_mul_right key hvb

end ArtinGaloisProofs.CompleteRingCompactness
