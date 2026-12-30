import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sum_projection_smul_eq_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hLD : PlaceDivisorFirstStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (π : Ω →ₗ[L] L) {ι : Type} [Fintype ι]
    (a : ι → Ω) (x : ι → C.F) (hx : ∀ i, x i ∈ C.FunctionSubfieldOver L) (h0 : ∑ i, a i • x i = 0) :
    ∑ i, ((π (a i) : L) : Ω) • x i = 0 := by
  let e := Fintype.equivFin ι
  have h1 : ∑ j : Fin (Fintype.card ι), a (e.symm j) • x (e.symm j) = 0 := by
    rw [← h0]; exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have h2 := hLD p K k Ω hp hU C hC L π _ (fun j => a (e.symm j)) (fun j => x (e.symm j))
    (fun j => hx _) h1
  rw [← h2]; exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm

theorem smul_mem_functionsOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (c : L) {x : C.F} (hx : x ∈ C.FunctionSubfieldOver L) : ((c : Ω) • x) ∈ C.FunctionSubfieldOver L := by
  rw [Algebra.smul_def]
  refine Subfield.mul_mem _ ?_ hx
  exact Subfield.subset_closure (Or.inr ⟨c, c.2, rfl⟩)

theorem exists_linearMap_apply_one_eq_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) :
    ∃ π : Ω →ₗ[L] L, π 1 = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
    (by rw [LinearMap.ker_eq_bot]; exact (algebraMap L Ω).injective)
  refine ⟨g, ?_⟩
  have := LinearMap.congr_fun hg 1
  simpa using this

end PadicSections.G.Mv
