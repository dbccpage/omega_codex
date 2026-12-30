import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.LocalDenominators
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem finsupp_sum_projection_smul_eq_zero (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (π : Ω →ₗ[L] L) (w : C.F →₀ Ω)
    (hw : ∀ x ∈ w.support, x ∈ C.FunctionSubfieldOver L) (h0 : w.sum (fun x r => r • x) = 0) :
    w.sum (fun x r => ((π r : L) : Ω) • x) = 0 := by
  let e := w.support.equivFin
  have key := placeDivisorFirstStatement_holds p K k Ω hp hU C hC L π w.support.card (fun j => w (e.symm j))
    (fun j => (e.symm j : C.F)) (fun j => hw _ (e.symm j).2)
  have hs : ∀ (g : C.F → Ω → C.F), w.sum g = ∑ j, g (e.symm j : C.F) (w (e.symm j)) := by
    intro g
    rw [Finsupp.sum, ← Finset.sum_coe_sort w.support]
    exact (Equiv.sum_comp e.symm (fun x : w.support => g (x : C.F) (w x))).symm
  rw [hs] at h0 ⊢
  exact key h0

theorem exists_linearMap_sum_mul_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    {ι : Type} (s : Finset ι) (γ μ : ι → Ω) (h : ∑ i ∈ s, γ i * μ i ≠ 0) :
    ∃ π : Ω →ₗ[L] L, ∑ i ∈ s, ((π (γ i) : L) : Ω) * μ i ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  let Bs := Module.Basis.ofVectorSpace L Ω
  classical
  let T := s.biUnion (fun i => (Bs.repr (γ i)).support)
  have hγ : ∀ i ∈ s, γ i = ∑ b ∈ T, ((Bs.coord b (γ i) : L) : Ω) * Bs b := by
    intro i hi
    conv_lhs => rw [← Bs.linearCombination_repr (γ i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (Bs.repr (γ i)).support) hi)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Module.Basis.coord_apply, Algebra.smul_def]; rfl
    · intro b _; rw [zero_smul]
  apply h
  calc ∑ i ∈ s, γ i * μ i = ∑ i ∈ s, ∑ b ∈ T, ((Bs.coord b (γ i) : L) : Ω) * Bs b * μ i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        conv_lhs => rw [hγ i hi]
        rw [Finset.sum_mul]
    _ = ∑ b ∈ T, Bs b * ∑ i ∈ s, ((Bs.coord b (γ i) : L) : Ω) * μ i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [hc (Bs.coord b), mul_zero]

end PadicSections.G.Mv
