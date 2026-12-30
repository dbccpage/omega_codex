import Gln.ForMathlib.LinearAlgebra.BaseChange.Basic

open Matrix

namespace Submodule

variable {ι κ : Type*} {U : Submodule ℚ (ι → ℚ)} {a : ι → ℚ}

@[simp] theorem cast_mem_realSpan_iff : ((↑) ∘ a : ι → ℝ) ∈ U.realSpan ↔ a ∈ U :=
  algebraMap_comp_mem_piBaseChange_iff

theorem intCast_mem_realSpan_iff {a : ι → ℤ} :
    ((↑) ∘ a : ι → ℝ) ∈ U.realSpan ↔ ((↑) ∘ a : ι → ℚ) ∈ U := by
  simpa [Function.comp_def] using cast_mem_realSpan_iff (U := U) (a := (↑) ∘ a)

theorem realSpan_le {W : Submodule ℝ (ι → ℝ)} :
    U.realSpan ≤ W ↔ ∀ a ∈ U, ((↑) ∘ a : ι → ℝ) ∈ W :=
  piBaseChange_le

theorem realSpan_span (S : Set (ι → ℚ)) :
    (span ℚ S).realSpan = span ℝ ((fun a => ((↑) ∘ a : ι → ℝ)) '' S) :=
  piBaseChange_span S

theorem realSpan_iSup {α : Sort*} (U : α → Submodule ℚ (ι → ℚ)) :
    (⨆ a, U a).realSpan = ⨆ a, (U a).realSpan := by
  rw [iSup_eq_span, realSpan_span, Set.image_iUnion, span_iUnion]
  rfl

theorem mem_piBaseChange_iff_re_im_mem_realSpan {z : ι → ℂ} :
    z ∈ U.piBaseChange ℂ ↔ Complex.re ∘ z ∈ U.realSpan ∧ Complex.im ∘ z ∈ U.realSpan := by
  rw [← mem_piBaseChange_iff_re_im, piBaseChange_piBaseChange]

theorem re_comp_mem_realSpan {w : ι → ℂ} (hw : w ∈ U.piBaseChange ℂ) :
    Complex.re ∘ w ∈ U.realSpan :=
  (mem_piBaseChange_iff_re_im_mem_realSpan.1 hw).1

theorem ofReal_mem_piBaseChange_iff {a : ι → ℝ} :
    Complex.ofReal ∘ a ∈ U.piBaseChange ℂ ↔ a ∈ U.realSpan := by
  rw [← piBaseChange_piBaseChange (F := ℝ)]
  exact algebraMap_comp_mem_piBaseChange_iff

variable [Fintype ι]

theorem map_ofReal_mulVec_mem_piBaseChange {A : Matrix ι ι ℝ}
    (stable : ∀ x ∈ U.realSpan, A *ᵥ x ∈ U.realSpan) {z : ι → ℂ} (hz : z ∈ U.piBaseChange ℂ) :
    A.map Complex.ofReal *ᵥ z ∈ U.piBaseChange ℂ := by
  rw [← piBaseChange_piBaseChange (F := ℝ)] at hz ⊢
  exact map_mulVec_mem_piBaseChange stable hz

theorem realSpan_sInf (S : Set (Submodule ℚ (ι → ℚ))) :
    (sInf S).realSpan = ⨅ U ∈ S, U.realSpan := by
  simp only [sInf_eq_iInf, realSpan, piBaseChange_iInf]

theorem realSpan_map (A : Matrix κ ι ℚ) :
    (U.map A.mulVecLin).realSpan = U.realSpan.map (A.map ((↑) : ℚ → ℝ)).mulVecLin :=
  piBaseChange_map ℝ U A

omit [Fintype ι] in
theorem _root_.Matrix.map_intCast_map_ratCast {K : Type*} [DivisionRing K] (A : Matrix κ ι ℤ) :
    (A.map ((↑) : ℤ → ℚ)).map ((↑) : ℚ → K) = A.map (↑) := by
  ext
  simp

omit [Fintype ι] in
theorem _root_.Matrix.map_ratCast_map {K L F : Type*} [Field K] [Field L] [FunLike F K L]
    [RingHomClass F K L] (f : F) (A : Matrix κ ι ℚ) : (A.map ((↑) : ℚ → K)).map f = A.map (↑) := by
  ext
  simp

theorem realSpan_comap [Fintype κ] (A : Matrix κ ι ℚ) (W : Submodule ℚ (κ → ℚ)) :
    (W.comap A.mulVecLin).realSpan = W.realSpan.comap (A.map ((↑) : ℚ → ℝ)).mulVecLin :=
  ext fun _ ↦ mem_piBaseChange_comap_iff

omit [Fintype ι] in
variable (U) in
theorem realSpan_subset_closure :
    (U.realSpan : Set (ι → ℝ)) ⊆ closure ((fun a => (↑) ∘ a) '' (U : Set (ι → ℚ))) := by
  intro x hx
  obtain ⟨s, hs, c, rfl⟩ := (mem_span_image_iff_exists_fun ℝ).1 hx
  refine map_mem_closure (f := fun c : s → ℝ => ∑ v, c v • algebraMap ℚ ℝ ∘ v.1) (by fun_prop)
    (DenseRange.piMap (fun _ => Rat.denseRange_cast) c) ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨∑ v, q v • v.1, U.sum_smul_mem _ fun v _ => hs v.2, funext fun i => by simp⟩

theorem _root_.Matrix.ratCast_comp_mulVec {ι κ K : Type*} [Fintype ι] [Field K] [CharZero K]
    (A : Matrix κ ι ℚ) (a : ι → ℚ) : ((↑) ∘ (A *ᵥ a) : κ → K) = A.map (↑) *ᵥ ((↑) ∘ a) :=
  funext ((Rat.castHom K).map_mulVec A a)

theorem _root_.Matrix.ofReal_comp_ratCast_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℚ)
    (v : ι → ℝ) : Complex.ofReal ∘ (A.map (↑) *ᵥ v) = A.map (↑) *ᵥ (Complex.ofReal ∘ v) := by
  ext k
  simp [mulVec, dotProduct]

theorem _root_.Matrix.map_ofReal_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℝ)
    (B : Matrix κ μ ℝ) : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem _root_.Matrix.re_comp_map_ofReal_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ)
    (z : ι → ℂ) : Complex.re ∘ (A.map Complex.ofReal).mulVec z = A.mulVec (Complex.re ∘ z) :=
  A.comp_map_mulVec Complex.reLm z

theorem _root_.Matrix.im_comp_map_ofReal_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ)
    (z : ι → ℂ) : Complex.im ∘ (A.map Complex.ofReal).mulVec z = A.mulVec (Complex.im ∘ z) :=
  A.comp_map_mulVec Complex.imLm z

theorem _root_.Matrix.ofReal_comp_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (v : ι → ℝ) :
    Complex.ofReal ∘ A.mulVec v = (A.map Complex.ofReal).mulVec (Complex.ofReal ∘ v) :=
  funext (Complex.ofRealHom.map_mulVec A v)

end Submodule

open Complex Module in
theorem Submodule.two_mul_finrank_piBaseChange_inf_eigenspace {ι : Type} [Fintype ι]
    {V W : Submodule ℝ (ι → ℝ)} {A : Matrix ι ι ℝ} {c : ℝ} (hc : c ≠ 0)
    (stable : ∀ x ∈ W, A *ᵥ x ∈ W)
    (mem_V : ∀ x, x ∈ V ↔ x ∈ W ∧ A *ᵥ A *ᵥ x = -c ^ 2 • x) :
    2 * finrank ℂ ↥(W.piBaseChange ℂ ⊓ End.eigenspace (A.map ofReal).mulVecLin (c * I)) =
      finrank ℝ V := by
  set E := W.piBaseChange ℂ ⊓ End.eigenspace (A.map ofReal).mulVecLin (c * I)
  have mem_iff (z : ι → ℂ) : z ∈ E ↔ (re ∘ z ∈ W ∧ im ∘ z ∈ W) ∧
      A *ᵥ (re ∘ z) = -c • im ∘ z ∧ A *ᵥ (im ∘ z) = c • re ∘ z := by
    rw [mem_inf, mem_piBaseChange_iff_re_im, End.mem_eigenspace_iff, mulVecLin_apply]
    simp [funext_iff, Complex.ext_iff, forall_and, mulVec, dotProduct]
  let real := ofRealAm.toLinearMap.compLeft ι
  let L := real - I • real ∘ₗ (c⁻¹ • A.mulVecLin)
  have re_L (x) : re ∘ L x = x := by simp [L, real, funext_iff]
  have im_L (x) : im ∘ L x = -c⁻¹ • A *ᵥ x := by simp [L, real, funext_iff]
  have image : V.map L = E.restrictScalars ℝ := by
    refine le_antisymm (map_le_iff_le_comap.2 fun x hx ↦ (mem_iff _).2 ?_) fun z hz ↦ ?_
    · obtain ⟨mem, sq⟩ := (mem_V x).1 hx
      rw [re_L, im_L, mulVec_smul, sq]
      exact ⟨⟨mem, W.smul_mem _ (stable x mem)⟩, by simp [hc], by simp [smul_smul, pow_two, hc]⟩
    · obtain ⟨⟨mem, -⟩, eigen_re, eigen_im⟩ := (mem_iff z).1 hz
      have sq : A *ᵥ A *ᵥ (re ∘ z) = -c ^ 2 • re ∘ z := by
        rw [eigen_re, mulVec_smul, eigen_im, smul_smul, neg_mul, pow_two]
      exact ⟨re ∘ z,
        (mem_V _).2 ⟨mem, sq⟩, by simp [L, real, eigen_re, hc, funext_iff, Complex.ext_iff]⟩
  rw [(V.equivMapOfInjective L (Function.LeftInverse.injective re_L)).finrank_eq, image,
    ← finrank_real_complex]
  exact finrank_mul_finrank ℝ ℂ E
