import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.TraceForm.DualBasis
import Gln.AnabelianGeometry.Foundations.Algebra.SemisimpleMatrixAlgebras.Lemmas

noncomputable section

namespace PadicSections.G.EquivariantProjection₂

open PadicSections.G.RegularTraceForm PadicSections.G.TraceFormCasimirElement Matrix

theorem exists_equivariant_projection_onto_span (F : Type) [Field F] [CharZero F] (n : Type) [Fintype n] [DecidableEq n]
    (E : Subalgebra ℚ (Matrix n n F)) (hfin : FiniteDimensional ℚ E) (hss : IsSemisimpleRing E) :
    ∃ π : Matrix n n F →ₗ[F] Matrix n n F,
      (∀ y, π y ∈ Submodule.span F (E : Set (Matrix n n F))) ∧
      (∀ a ∈ E, ∀ y, π (a * y) = a * π y) ∧ π 1 = 1 := by
  haveI : FiniteDimensional ℚ E := hfin
  have hnd := PadicSections.G.NondegenerateForm.regularTraceForm_nondegenerate_of_isSemisimpleRing (A := E)
  let S := Submodule.span F (E : Set (Matrix n n F))
  have hSmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact E.mul_mem hu hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective S.subtype S.ker_subtype
  let p : Matrix n n F →ₗ[F] Matrix n n F := S.subtype ∘ₗ g
  have hp1 : ∀ y, p y ∈ S := fun y => (g y).2
  have hp2 : ∀ s ∈ S, p s = s := by
    intro s hs
    have := congrArg (fun h => h ⟨s, hs⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    simp [p, this]
  let bb := traceFormBasis E
  let dd := traceFormDualBasis hnd
  let π : Matrix n n F →ₗ[F] Matrix n n F :=
    ∑ i, (LinearMap.mulLeft F ((bb i : E) : Matrix n n F)) ∘ₗ p ∘ₗ
      (LinearMap.mulLeft F ((dd i : E) : Matrix n n F))
  have hπ : ∀ y, π y = ∑ i, ((bb i : E) : Matrix n n F) * p (((dd i : E) : Matrix n n F) * y) := by
    intro y
    simp [π]
  refine ⟨π, ?_, ?_, ?_⟩
  · intro y
    rw [hπ]
    exact Submodule.sum_mem _ fun i _ => hSmul _ (Submodule.subset_span (bb i).2) _ (hp1 _)
  · intro a ha y
    let β : E →ₗ[ℚ] E →ₗ[ℚ] Matrix n n F :=
      LinearMap.mk₂ ℚ (fun P Q => (P : Matrix n n F) * p ((Q : Matrix n n F) * y))
        (fun P P' Q => by simp [add_mul])
        (fun c P Q => by simp [smul_mul_assoc])
        (fun P Q Q' => by simp [add_mul, mul_add])
        (fun c P Q => by simp [smul_mul_assoc, map_rat_smul])
    have hc := regularTraceForm_casimir_identity hnd β ⟨a, ha⟩
    simp only [β, LinearMap.mk₂_apply, Subalgebra.coe_mul] at hc
    rw [hπ, hπ, Finset.mul_sum]
    simp_rw [← Matrix.mul_assoc]
    rw [hc]
  · rw [hπ]
    simp_rw [Matrix.mul_one]
    have h1 : ∀ i, p ((dd i : E) : Matrix n n F) = ((dd i : E) : Matrix n n F) :=
      fun i => hp2 _ (Submodule.subset_span (dd i).2)
    simp_rw [h1]
    have h2 := congrArg Subtype.val (traceForm_casimir_one hnd)
    simpa using h2

end PadicSections.G.EquivariantProjection₂
