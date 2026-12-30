import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismIdempotent.Statements
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.TraceForm.DualBasis
import Gln.AnabelianGeometry.Foundations.Algebra.SemisimpleMatrixAlgebras.Lemmas

noncomputable section

namespace PadicSections.G.SemisimpleIdempotent

open PadicSections.G.RegularTraceForm PadicSections.G.TraceFormCasimirElement Matrix

theorem i1 : PadicSections.G.Statements₃.I1 := by
  intro F _ _ n _ _ E W 𝒜 hfin hss h𝒜 hsup
  have : FiniteDimensional ℚ E := hfin
  have hnd := PadicSections.G.NondegenerateForm.regularTraceForm_nondegenerate_of_isSemisimpleRing (A := E)
  set S := Submodule.span F (E : Set (Matrix n n F)) with hSdef
  have hSmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact E.mul_mem hu hv
  let R : Submodule F (Matrix n n F) :=
    { carrier := {r | r ∈ S ∧ ∀ v, r *ᵥ v ∈ W}
      add_mem' := fun {a b} ha hb => ⟨S.add_mem ha.1 hb.1, fun v => by
        rw [Matrix.add_mulVec]; exact W.add_mem (ha.2 v) (hb.2 v)⟩
      zero_mem' := ⟨S.zero_mem, fun v => by rw [Matrix.zero_mulVec]; exact W.zero_mem⟩
      smul_mem' := fun c a ha => ⟨S.smul_mem c ha.1, fun v => by
        rw [Matrix.smul_mulVec]; exact W.smul_mem c (ha.2 v)⟩ }
  have hRmem : ∀ r, r ∈ R ↔ r ∈ S ∧ ∀ v, r *ᵥ v ∈ W := fun r => Iff.rfl
  have hRmul : ∀ r ∈ R, ∀ a ∈ S, r * a ∈ R := by
    intro r hr a ha
    refine (hRmem _).mpr ⟨hSmul _ ((hRmem r).mp hr).1 _ ha, fun v => ?_⟩
    rw [← Matrix.mulVec_mulVec]
    exact ((hRmem r).mp hr).2 _
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective R.subtype R.ker_subtype
  let P0 : Matrix n n F →ₗ[F] Matrix n n F := R.subtype ∘ₗ g
  have hP1 : ∀ y, P0 y ∈ R := fun y => (g y).2
  have hP2 : ∀ s ∈ R, P0 s = s := by
    intro s hs
    have := congrArg (fun h => h ⟨s, hs⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    simp [P0, this]
  let bb := traceFormBasis E
  let dd := traceFormDualBasis hnd
  let e : Matrix n n F := ∑ i, P0 ((bb i : E) : Matrix n n F) * ((dd i : E) : Matrix n n F)
  have hdS : ∀ i, ((dd i : E) : Matrix n n F) ∈ S := fun i => Submodule.subset_span (dd i).2
  have hbS : ∀ i, ((bb i : E) : Matrix n n F) ∈ S := fun i => Submodule.subset_span (bb i).2
  have heR : e ∈ R := R.sum_mem fun i _ => hRmul _ (hP1 _) _ (hdS i)
  have key : ∀ r ∈ S, ∑ i, P0 (r * ((bb i : E) : Matrix n n F)) * ((dd i : E) : Matrix n n F) = e * r := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      let β : E →ₗ[ℚ] E →ₗ[ℚ] Matrix n n F :=
        LinearMap.mk₂ ℚ (fun P Q => P0 (P : Matrix n n F) * (Q : Matrix n n F))
          (fun P P' Q => by simp [add_mul])
          (fun c P Q => by simp [map_rat_smul, smul_mul_assoc])
          (fun P Q Q' => by simp [mul_add])
          (fun c P Q => by simp [mul_smul_comm])
      have hc := regularTraceForm_casimir_identity hnd β ⟨x, hx⟩
      simp only [β, LinearMap.mk₂_apply, Subalgebra.coe_mul] at hc
      rw [hc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_assoc]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, ← hx, ← hy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_mul, map_add, add_mul]
    | smul c x _ hx =>
      rw [mul_smul_comm, ← hx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_mul_assoc]
  have hone : ∑ i, ((bb i : E) : Matrix n n F) * ((dd i : E) : Matrix n n F) = 1 := by
    have h2 := congrArg Subtype.val (traceForm_casimir_one hnd)
    simpa using h2
  have hR : ∀ r ∈ R, e * r = r := by
    intro r hr
    rw [← key r ((hRmem r).mp hr).1]
    have : ∀ i, P0 (r * ((bb i : E) : Matrix n n F)) = r * ((bb i : E) : Matrix n n F) :=
      fun i => hP2 _ (hRmul _ hr _ (hbS i))
    simp_rw [this, Matrix.mul_assoc, ← Finset.mul_sum, hone, Matrix.mul_one]
  refine ⟨e, ((hRmem e).mp heR).1, hR e heR, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [Matrix.toLin'_apply]
    exact ((hRmem e).mp heR).2 v
  · rw [← hsup]
    refine iSup₂_le fun a ha => ?_
    have haR : a ∈ R := by
      refine (hRmem a).mpr ⟨h𝒜 ha, fun v => ?_⟩
      rw [← hsup]
      exact (le_iSup₂ (f := fun a (_ : a ∈ 𝒜) => LinearMap.range a.mulVecLin) a ha) ⟨v, rfl⟩
    rintro _ ⟨v, rfl⟩
    refine ⟨a *ᵥ v, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hR a haR]
    rfl

end PadicSections.G.SemisimpleIdempotent
