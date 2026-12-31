import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.ClosureIsomorphism

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_finiteDimensional_containing_images (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F]
    (C : Type) [Field C] [Algebra (RatFunc F) C] (hfd : FiniteDimensional (RatFunc F) C)
    (ι : C →+* HE.Cl (RatFunc (ZMod p))) (φ : HE.Cl C ≃+* HE.Cl (RatFunc (ZMod p)))
    (hφ : ∀ c : C, φ (algebraMap C (HE.Cl C) c) = ι c)
    (E' : IntermediateField C (HE.Cl C)) (hE' : FiniteDimensional C E') :
    ∃ E : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))),
      FiniteDimensional (RatFunc (ZMod p)) E ∧ (∀ c, ι c ∈ E) ∧ ∀ x ∈ E', φ x ∈ E := by
  let bC := Module.finBasis (RatFunc F) C
  let bE := Module.finBasis C E'
  let ψ : RatFunc F →+* HE.Cl (RatFunc (ZMod p)) := ι.comp (algebraMap (RatFunc F) C)
  let S : Set (HE.Cl (RatFunc (ZMod p))) :=
    Set.range (fun c : F => ψ (RatFunc.C c)) ∪ {ψ RatFunc.X} ∪ Set.range (fun i => ι (bC i)) ∪
      Set.range (fun i => φ (bE i : HE.Cl C))
  have hSf : S.Finite :=
    (((Set.finite_range _).union (Set.finite_singleton _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  haveI : Finite S := hSf.to_subtype
  let E := IntermediateField.adjoin (RatFunc (ZMod p)) S
  have hfin : FiniteDimensional (RatFunc (ZMod p)) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hS : ∀ x ∈ S, x ∈ E := fun x hx => IntermediateField.subset_adjoin _ _ hx
  have hψ : ∀ r, ψ r ∈ E.toSubfield :=
    map_ratFunc_mem_of_X_mem_of_C_mem ψ E.toSubfield (hS _ (Or.inl (Or.inl (Or.inr rfl))))
      (fun c => hS _ (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩))))
  have hι : ∀ c, ι c ∈ E := by
    intro c
    rw [← bC.sum_repr c, map_sum]
    refine E.sum_mem (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul]
    exact E.mul_mem (hψ _) (hS _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  refine ⟨E, hfin, hι, fun x hx => ?_⟩
  have hx' : x = ((⟨x, hx⟩ : E') : HE.Cl C) := rfl
  rw [hx', ← bE.sum_repr ⟨x, hx⟩, IntermediateField.coe_sum, map_sum]
  refine E.sum_mem (fun i _ => ?_)
  rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, hφ]
  exact E.mul_mem (hι _) (hS _ (Or.inr ⟨i, rfl⟩))

end G
end PadicSections
