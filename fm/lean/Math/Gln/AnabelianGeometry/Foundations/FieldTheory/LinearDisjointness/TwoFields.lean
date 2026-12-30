import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.FreeImpliesDisjoint
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.IndependentFamilies

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def AlgClosureOverBase {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (E : IntermediateField K Ω) : IntermediateField (k0 K k Ω) Ω :=
  IntermediateField.adjoin (k0 K k Ω) {y : Ω | IsAlgebraic E y}

def FieldAdjoinOverBase {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (L : IntermediateField K Ω) : IntermediateField (k0 K k Ω) Ω :=
  IntermediateField.adjoin (k0 K k Ω) (L : Set Ω)

def FreenessOverBase : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ →
      DualOfLinearIndependent.Fr (AlgClosureOverBase (k := k) (S.E₀ (k0 K k Ω))) (FieldAdjoinOverBase (k := k) L)

theorem linearDisjoint_of_freenessOverBase (hF : FreenessOverBase) : L2 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S hS L hL hG π r c γ hc hγ hsum
  have : IsAlgClosed (k0 K k Ω) := isAlgClosed_constants₃ hU
  have hb : ∀ i, c i ∈ FieldAdjoinOverBase (k := k) L := fun i => IntermediateField.subset_adjoin _ _ (hc i)
  have ha : ∀ i, γ i ∈ AlgClosureOverBase (k := k) (S.E₀ (k0 K k Ω)) :=
    fun i => IntermediateField.subset_adjoin _ _ (hγ i)
  let μ : FieldAdjoinOverBase (k := k) L →ₗ[k0 K k Ω] Ω :=
    (Algebra.linearMap (k0 K k Ω) Ω).comp (π.comp (FieldAdjoinOverBase (k := k) L).val.toLinearMap)
  have hsum' : ∑ i, γ i * c i = 0 := by
    rw [← hsum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have := DualOfLinearIndependent.proj_right _ _ (hF p K k Ω hp hU h T hT C₁ C₂ S hS L hL hG) γ c ha hb hsum' μ
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  rfl

end PadicSections.G
