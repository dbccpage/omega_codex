import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspWeights.WeightTwo

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K]

theorem evOpen (a : HE.Cl K) (P : HE.Cl K → Prop) : IsOpen {i : HE.GK K | P (i a)} := by
  have hfd : FiniteDimensional K (IntermediateField.adjoin K {a}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have hU : IsOpen ((IntermediateField.adjoin K {a}).fixingSubgroup : Set (HE.GK K)) :=
    IntermediateField.fixingSubgroup_isOpen _
  rw [isOpen_iff_mem_nhds]
  intro i hi
  have ho : IsOpen {j : HE.GK K | i⁻¹ * j ∈ (IntermediateField.adjoin K {a}).fixingSubgroup} :=
    hU.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (ho.mem_nhds (by simp)) ?_
  intro j hj
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hj a (IntermediateField.mem_adjoin_simple_self K a)
  have : j a = i a := by
    have e : j = i * (i⁻¹ * j) := by group
    rw [e, AlgEquiv.mul_apply, hfix]
  show P (j a)
  rw [this]; exact hi

theorem evClosed (a : HE.Cl K) (P : HE.Cl K → Prop) : IsClosed {i : HE.GK K | P (i a)} := by
  have := evOpen a (fun x => ¬ P x)
  rw [← isOpen_compl_iff]
  convert this using 1
  ext i; simp

theorem inertClosed (v : ValuationSubring (HE.Cl K)) : IsClosed {i : HE.GK K | HE.InertAt i v} := by
  have h1 : IsClosed (⋂ a : HE.Cl K, {i : HE.GK K | (i a ∈ v ↔ a ∈ v)}) :=
    isClosed_iInter fun a => evClosed a (fun x => (x ∈ v ↔ a ∈ v))
  have h2 : IsClosed (⋂ a : HE.Cl K, {i : HE.GK K | a ∈ v → v.valuation (i a - a) < 1}) :=
    isClosed_iInter fun a => evClosed a (fun x => a ∈ v → v.valuation (x - a) < 1)
  convert h1.inter h2 using 1
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rfl

end
end AffineCurveCorrespondences
end G
end PadicSections
