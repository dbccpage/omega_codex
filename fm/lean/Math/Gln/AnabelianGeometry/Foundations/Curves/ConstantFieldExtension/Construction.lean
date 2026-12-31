import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Irreducibility

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_constantExtension_finrank_eq (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (m : ℕ)
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) (hm : 1 ≤ m) :
    ∃ (ka' K' : Type) (_ : Field ka') (_ : Field K') (_ : Algebra ka' K') (_ : Algebra ka ka')
      (_ : Algebra K K'), Nat.card ka' = Nat.card ka ^ m ∧
      (∀ a, algebraMap K K' (algebraMap ka K a) = algebraMap ka' K' (algebraMap ka ka' a)) ∧
      Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) = ⊤ ∧
      Module.finrank K K' = m ∧ Module.Finite K K' ∧ Module.finrank ka ka' = m := by
  haveI : Fact (ringChar ka).Prime := ⟨CharP.char_is_prime ka _⟩
  haveI : NeZero m := ⟨by omega⟩
  let L := FiniteField.Extension ka (ringChar ka) m
  let pb := Field.powerBasisOfFiniteOfSeparable ka L
  let f := minpoly ka pb.gen
  have hfm : f.Monic := minpoly.monic pb.isIntegral_gen
  have hfi : Irreducible f := minpoly.irreducible pb.isIntegral_gen
  haveI : Fact (Irreducible (f.map (algebraMap ka K))) := ⟨irreducible_map_of_algebraically_closed_in hK hfm hfi⟩
  let K' := AdjoinRoot (f.map (algebraMap ka K))
  have hroot : aeval (AdjoinRoot.root (f.map (algebraMap ka K))) (minpoly ka pb.gen) = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  let φ : L →ₐ[ka] K' := pb.lift (AdjoinRoot.root _) hroot
  letI iA : Algebra L K' := φ.toRingHom.toAlgebra
  have hφ : ∀ x, algebraMap L K' x = φ x := fun _ => rfl
  have hdim : Module.finrank ka L = m := FiniteField.finrank_extension ka (ringChar ka) m
  have hf0 : f.map (algebraMap ka K) ≠ 0 := (hfm.map _).ne_zero
  let pK := AdjoinRoot.powerBasis hf0
  refine ⟨L, K', inferInstance, inferInstance, iA, inferInstance, inferInstance,
    FiniteField.natCard_extension ka (ringChar ka) m, ?_, ?_, ?_, pK.finite, hdim⟩
  · intro a
    rw [hφ, φ.commutes, IsScalarTower.algebraMap_apply ka K K']
  · rw [eq_top_iff]
    rintro x -
    have hx : x ∈ Algebra.adjoin K {AdjoinRoot.root (f.map (algebraMap ka K))} := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      apply Subfield.subset_closure
      right
      exact ⟨pb.gen, by rw [hφ]; exact pb.lift_gen _ hroot⟩
    | algebraMap r => exact Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  · rw [pK.finrank, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_map, ← hdim, pb.finrank,
      ← pb.natDegree_minpoly]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
