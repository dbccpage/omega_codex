import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FractionField

noncomputable section

namespace PadicSections.G.ThetaVarieties

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem exists_linearIndependent_forall_mem_span_range (F₀ : Subfield F) (hK0 : ∀ c : K, algebraMap K F c ∈ F₀) {d : ℕ}
    (y : Fin d → F) (hy : ∀ j, y j ∈ Submodule.span Ω (F₀ : Set F)) :
    ∃ (N : ℕ) (v : Fin N → F), (∀ i, v i ∈ F₀) ∧ LinearIndependent K v ∧
      ∀ j, y j ∈ Submodule.span Ω (Set.range v) := by
  classical
  let iK0 : Algebra K F₀ := ((algebraMap K F).codRestrict F₀ hK0).toAlgebra
  let bF := Module.Basis.ofVectorSpace K F₀
  let vg : _ → F := fun i => (bF i : F)
  have hsm : ∀ (r : K) (y : F₀), ((r • y : F₀) : F) = algebraMap K F r * (y : F) := by
    intro r y; rw [Algebra.smul_def]; rfl
  have hv : LinearIndependent K vg := by
    let g : F₀ →ₗ[K] F :=
      { toFun := fun x => (x : F)
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          show ((c • x : F₀) : F) = c • (x : F)
          rw [hsm, Algebra.smul_def] }
    exact bF.linearIndependent.map' g (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
  have hsub : Submodule.span Ω (F₀ : Set F) ≤ Submodule.span Ω (Set.range vg) := by
    rw [Submodule.span_le]
    intro f hf
    have e := bF.linearCombination_repr ⟨f, hf⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at e
    have e' := congr_arg F₀.subtype e
    rw [map_sum] at e'
    simp only [Subfield.subtype_apply, hsm] at e'
    change f ∈ (Submodule.span Ω (Set.range vg) : Set F)
    rw [← e']
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [IsScalarTower.algebraMap_apply K Ω F, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using fun j => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hsub (hy j))
  let S := Finset.univ.biUnion fun j => (c j).support
  let e := S.equivFin
  refine ⟨S.card, fun k => vg (e.symm k), fun k => (bF _).2,
    hv.comp _ (Subtype.val_injective.comp e.symm.injective), fun j => ?_⟩
  rw [← hc j, Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨e ⟨i, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hi⟩⟩, by simp⟩)

theorem exists_common_denominator_mem_span_subfield (F₀ : Subfield F)
    (htop : ∀ x : F, x ∈ Subfield.closure ((F₀ : Set F) ∪ Set.range (algebraMap Ω F))) :
    ∀ (d : ℕ) (x : Fin d → F), ∃ h ∈ Submodule.span Ω (F₀ : Set F), h ≠ 0 ∧
      ∀ j, h * x j ∈ Submodule.span Ω (F₀ : Set F) := by
  intro d
  induction d with
  | zero =>
    intro x
    exact ⟨1, Submodule.subset_span F₀.one_mem, one_ne_zero, fun j => j.elim0⟩
  | succ d ih =>
    intro x
    obtain ⟨h', hh', hh0', hx'⟩ := ih (Fin.tail x)
    obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_mul_eq_mem_span_subfield F₀ htop (x 0)
    refine ⟨h' * b, mul_mem_span_subfield F₀ hh' hb, mul_ne_zero hh0' hb0, fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [mul_assoc, mul_comm b, e]; exact mul_mem_span_subfield F₀ hh' ha
    · have := hx' j
      simp only [Fin.tail] at this
      rw [mul_comm h' b, mul_assoc]; exact mul_mem_span_subfield F₀ hb this

end PadicSections.G.ThetaVarieties
