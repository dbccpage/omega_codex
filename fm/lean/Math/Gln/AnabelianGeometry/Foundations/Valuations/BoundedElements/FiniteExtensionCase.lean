import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.ReductionToRationalFunctionField

noncomputable section

namespace PadicSections.G.FiniteOverRationalField

open PadicSections.G.NorthcottReduction

theorem finiteOverRationalFunctionField_holds : FiniteOverRationalFunctionField := by
  intro p _ K _ _ hfg
  obtain ⟨s, hs⟩ := hfg
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  have htop : IntermediateField.adjoin (ZMod p) (s : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Subfield.closure (s : Set K) := by rw [hs]; exact Subfield.mem_top x
    exact (Subfield.closure_le.mpr (IntermediateField.subset_adjoin (ZMod p) (s : Set K)) :
      Subfield.closure (s : Set K) ≤ (IntermediateField.adjoin (ZMod p) (s : Set K)).toSubfield) hx
  have : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ZMod p) (s : Set K)
  have htf : t.Finite := s.finite_toSet.subset hts
  haveI := htf.to_subtype
  let e : Fin (Nat.card t) ≃ t := (Finite.equivFin t).symm
  let x : Fin (Nat.card t) → K := (↑) ∘ e
  have hx : IsTranscendenceBasis (ZMod p) x := ht.comp_equiv e
  let L := IntermediateField.adjoin (ZMod p) (Set.range x)
  let ψ := hx.1.aevalEquivField
  haveI : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have htopL : IntermediateField.adjoin L (s : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin (ZMod p) (s : Set K) := by rw [htop]; trivial
    have hle : IntermediateField.adjoin (ZMod p) (s : Set K) ≤
        (IntermediateField.adjoin L (s : Set K)).restrictScalars (ZMod p) :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L (s : Set K))
    exact hle hy
  have hfinL : Module.Finite L K := by
    haveI : Finite (s : Set K) := s.finite_toSet.to_subtype
    have h1 : FiniteDimensional L (IntermediateField.adjoin L (s : Set K)) :=
      IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
    exact Module.Finite.equiv
      ((IntermediateField.equivOfEq htopL).trans IntermediateField.topEquiv).toLinearEquiv
  let φ : MvRatFuncZMod p (Nat.card t) →+* K := (algebraMap L K).comp ψ.toRingHom
  refine ⟨Nat.card t, φ, ?_⟩
  letI : Algebra (MvRatFuncZMod p (Nat.card t)) K := φ.toAlgebra
  letI : Algebra (MvRatFuncZMod p (Nat.card t)) L := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower (MvRatFuncZMod p (Nat.card t)) L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfin0 : Module.Finite (MvRatFuncZMod p (Nat.card t)) L := by
    have hb : Function.Bijective (Algebra.linearMap (MvRatFuncZMod p (Nat.card t)) L) := ψ.bijective
    exact Module.Finite.equiv (LinearEquiv.ofBijective _ hb)
  exact Module.Finite.trans L K

end PadicSections.G.FiniteOverRationalField
