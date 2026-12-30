import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ReductionData
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicSubfield
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def FreeOverSet {ι Ω : Type} [Field Ω] (S : Set Ω) (v : ι → Ω) : Prop :=
  ∀ (s : Finset ι) (c : ι → Ω), (∀ i, c i ∈ S) → ∑ i ∈ s, c i * v i = 0 → ∀ i ∈ s, c i = 0

theorem linearIndependent_iff_freeOverSet {ι Ω : Type} [Field Ω] (M : Subfield Ω) (v : ι → Ω) :
    LinearIndependent M v ↔ FreeOverSet (M : Set Ω) v := by
  rw [linearIndependent_iff']
  constructor
  · intro h s c hc hs i hi
    have := h s (fun i => ⟨c i, hc i⟩) (by simpa [Subfield.smul_def] using hs) i hi
    simpa using congrArg Subtype.val this
  · intro h s g hg i hi
    exact Subtype.ext (h s (fun i => (g i : Ω)) (fun i => (g i).2)
      (by simpa [Subfield.smul_def] using hg) i hi)

theorem linearIndependent_of_freeOverSet {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω)
    (v : ι → Ω) (hv : FreeOverSet (F : Set Ω) v) : LinearIndependent F v := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  exact Subtype.ext (hv s (fun i => (g i : Ω)) (fun i => (g i).2)
    (by simpa [IntermediateField.smul_def] using hg) i hi)

theorem exists_dual_functional_of_independent {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω)
    {n : ℕ} (w : Fin n → Ω) (hli : LinearIndependent F w) (t0 : Fin n) :
    ∃ π : Ω →ₗ[F] F, ∀ t, π (w t) = if t = t0 then 1 else 0 := by
  let b := Module.Basis.span hli
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (b.coord t0)
  refine ⟨π, fun t => ?_⟩
  have hm : w t ∈ Submodule.span F (Set.range w) := Submodule.subset_span ⟨t, rfl⟩
  have h1 : π (w t) = b.coord t0 ⟨w t, hm⟩ := by
    rw [← hπ]; rfl
  have h2 : (⟨w t, hm⟩ : Submodule.span F (Set.range w)) = b t := by
    apply Subtype.ext; simp [b, Module.Basis.span_apply]
  rw [h1, h2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

end PadicSections.G.Mv
