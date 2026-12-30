import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
section gen
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (S : Set E)

abbrev ClosedSpan₂ : Submodule ℂ E := (Submodule.span ℂ S).topologicalClosure

instance closedSpan_completeSpace : CompleteSpace (ClosedSpan₂ S) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem eqOn_closedSpan {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (h : ∀ s ∈ S, A s = B s) :
    ∀ w ∈ ClosedSpan₂ S, A w = B w := by
  intro w hw
  have h1 : Set.EqOn A B (Submodule.span ℂ S) :=
    LinearMap.eqOn_span' (f := (A : E →ₗ[ℂ] F)) (g := (B : E →ₗ[ℂ] F)) h
  have h2 := h1.closure A.continuous B.continuous
  have hw' : w ∈ closure (Submodule.span ℂ S : Set E) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  exact h2 hw'

theorem orth_of (w : E) (h : ∀ s ∈ S, inner ℂ s w = 0) : w ∈ (ClosedSpan₂ S)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro s hs
  have := eqOn_closedSpan S (innerSL ℂ w) 0 (fun s hs' => by
    rw [innerSL_apply_apply, zero_apply, inner_eq_zero_symm]; exact h s hs') s hs
  rw [innerSL_apply_apply, zero_apply, inner_eq_zero_symm] at this
  exact this

theorem eq_of_inner (x y : E) (hx : x ∈ ClosedSpan₂ S) (hy : y ∈ ClosedSpan₂ S) (h : ∀ s ∈ S, inner ℂ s x = inner ℂ s y) : x = y := by
  have hm : x - y ∈ ClosedSpan₂ S := sub_mem hx hy
  have ho : x - y ∈ (ClosedSpan₂ S)ᗮ := orth_of S _ (fun s hs => by rw [inner_sub_right, h s hs, sub_self])
  have := Submodule.inner_right_of_mem_orthogonal hm ho
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this

theorem proj_self (w : E) (hw : w ∈ ClosedSpan₂ S) : (ClosedSpan₂ S).starProjection w = w :=
  (Submodule.starProjection_eq_self_iff).mpr hw

theorem proj_orth (w : E) (hw : w ∈ (ClosedSpan₂ S)ᗮ) : (ClosedSpan₂ S).starProjection w = 0 := by
  have h1 := Submodule.starProjection_apply_mem (ClosedSpan₂ S) w
  have h2 := Submodule.sub_starProjection_mem_orthogonal (K := ClosedSpan₂ S) w
  have h3 : (ClosedSpan₂ S).starProjection w ∈ (ClosedSpan₂ S)ᗮ := by
    have := sub_mem hw h2
    rwa [sub_sub_cancel] at this
  have := Submodule.inner_right_of_mem_orthogonal h1 h3
  rwa [inner_self_eq_zero] at this

theorem ext_K (A B : E →L[ℂ] E) (hA : ∀ w ∈ (ClosedSpan₂ S)ᗮ, A w = 0) (hB : ∀ w ∈ (ClosedSpan₂ S)ᗮ, B w = 0)
    (h : ∀ s ∈ S, A s = B s) : A = B := by
  ext w
  have hd : w = (ClosedSpan₂ S).starProjection w + (w - (ClosedSpan₂ S).starProjection w) := by abel
  have ho := Submodule.sub_starProjection_mem_orthogonal (K := ClosedSpan₂ S) w
  rw [hd, map_add, map_add, hA _ ho, hB _ ho, eqOn_closedSpan S A B h _ (Submodule.starProjection_apply_mem (ClosedSpan₂ S) w)]

theorem mapsTo_closedSpan (A : E →L[ℂ] E) (h : ∀ s ∈ S, A s ∈ ClosedSpan₂ S) : ∀ w ∈ ClosedSpan₂ S, A w ∈ ClosedSpan₂ S := by
  have hle : Submodule.span ℂ S ≤ (ClosedSpan₂ S).comap (A : E →ₗ[ℂ] E) := Submodule.span_le.mpr h
  have hcl : (Submodule.span ℂ S).topologicalClosure ≤ (ClosedSpan₂ S).comap (A : E →ₗ[ℂ] E) :=
    Submodule.topologicalClosure_minimal _ hle
      ((Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)).preimage A.continuous)
  exact fun w hw => hcl hw

theorem mem_K (x : E) (h : ∀ w ∈ (ClosedSpan₂ S)ᗮ, inner ℂ w x = 0) : x ∈ ClosedSpan₂ S := by
  rw [← Submodule.orthogonal_orthogonal (ClosedSpan₂ S), Submodule.mem_orthogonal]
  exact h

theorem subset_K : S ⊆ ClosedSpan₂ S := fun s hs =>
  Submodule.le_topologicalClosure _ (Submodule.subset_span hs)

end gen

theorem ip {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hg.toLp g) (hf.toLp f) = ∫ x, f x * star (g x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]
  rfl

end ArtinGaloisProofs.ClosedSpanOperatorsKey
