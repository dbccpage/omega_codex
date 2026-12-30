import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.TwoPointDivisorStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.Automorphism
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Frobenius
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FrobeniusOrbits
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumField
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField

noncomputable section

namespace PadicSections
namespace G

open HE

private theorem mem_compositum_of_mem_finite_intermediateField {K : Type} [Field K] (p : ℕ) (E : IntermediateField K (Cl K))
    [FiniteDimensional K E] : ∀ z ∈ E, z ∈ ConstantExtensionByBasis p E := by
  intro z hz
  have hsum := (Module.finBasis K E).sum_repr ⟨z, hz⟩
  have hz' : z = ∑ i, algebraMap K (Cl K) ((Module.finBasis K E).repr ⟨z, hz⟩ i) *
      (((Module.finBasis K E) i : E) : Cl K) := by
    have := congrArg (fun y : E => (y : Cl K)) hsum
    simp only [IntermediateField.coe_sum, Algebra.smul_def] at this
    exact this.symm
  rw [hz']
  refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ ?_
  · exact Subfield.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
  · exact finiteExtensionBasisImage_mem (p := p) E ⟨i, rfl⟩

theorem finiteExtensionHasFrobenius_holds : FiniteExtensionHasFrobenius := by
  intro p _ L₁ hkz hfin hL
  have hp : p.Prime := Fact.out
  have : CharP (Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Cl (RatFunc (ZMod p)))).injective p
  have hK : B.IsFunField (ZMod p) (RatFunc (ZMod p)) := ratFunc_isFunctionField p
  let M : IntermediateField (HE.kz (F := ZMod p) p) (Cl (RatFunc (ZMod p))) :=
    IntermediateField.extendScalars hkz
  have hfd : FiniteDimensional (HE.kz (F := ZMod p) p) M := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hkz] at hfin
    exact Module.finite_of_finrank_pos hfin
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (HE.kz (F := ZMod p) p) M).FG)
  set S : Set (Cl (RatFunc (ZMod p))) := (fun z : M => (z : Cl (RatFunc (ZMod p)))) '' (s : Set M)
    with hS
  have hSfin : Finite S := (s.finite_toSet.image _).to_subtype
  set E : IntermediateField (RatFunc (ZMod p)) (Cl (RatFunc (ZMod p))) :=
    IntermediateField.adjoin _ S with hE
  have hEfin : FiniteDimensional (RatFunc (ZMod p)) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hEL : E ≤ L₁ := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨z, -, rfl⟩
    exact (IntermediateField.mem_extendScalars hkz).mp z.2)
  have heq : L₁.toSubfield = ConstantExtensionByBasis p E := by
    apply le_antisymm
    · intro y hy
      have hyM : (⟨y, (IntermediateField.mem_extendScalars hkz).mpr hy⟩ : M) ∈
          Submodule.span (HE.kz (F := ZMod p) p) (s : Set M) := by rw [hs]; trivial
      have key : ∀ z ∈ Submodule.span (HE.kz (F := ZMod p) p) (s : Set M),
          (z : Cl (RatFunc (ZMod p))) ∈ ConstantExtensionByBasis p E := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem x hx => exact mem_compositum_of_mem_finite_intermediateField p E _ (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
        | zero => exact Subfield.zero_mem _
        | add x y _ _ hx hy => exact Subfield.add_mem _ hx hy
        | smul a x _ hx =>
          have e : ((a • x : M) : Cl (RatFunc (ZMod p))) =
              (a : Cl (RatFunc (ZMod p))) * (x : Cl (RatFunc (ZMod p))) := rfl
          rw [e]
          refine Subfield.mul_mem _ ?_ hx
          refine (Subfield.closure_mono ?_) (show _ ∈ (HE.kz (F := ZMod p) p).toSubfield from a.2)
          rintro z (h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (kSet_subset_closureConstantField h))
      exact key _ hyM
    · refine Subfield.closure_le.mpr ?_
      rintro z ((⟨a, rfl⟩ | hz) | hz)
      · exact L₁.algebraMap_mem a
      · exact hL hz
      · exact hEL (finiteExtensionBasisImage_sub E hz)
  have hT : ∃ T : Set (Cl (RatFunc (ZMod p))), T.Finite ∧ L₁.toSubfield = Subfield.closure
      (Set.range (algebraMap (RatFunc (ZMod p)) (Cl (RatFunc (ZMod p)))) ∪
        (ClosureConstantField (K := RatFunc (ZMod p)) p : Set (Cl (RatFunc (ZMod p)))) ∪ T) :=
    ⟨FiniteExtensionBasisImage E, finiteExtensionBasisImage_fin E, heq⟩
  have hKL : ∀ a : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (Cl (RatFunc (ZMod p))) a ∈
      L₁.toSubfield := fun a => L₁.algebraMap_mem a
  have hac : IsAlgClosed (ClosureConstantField (K := RatFunc (ZMod p)) p) := isAlgClosed_closureConstantField hp
  have hfun := functionFieldOverClosureConstants_holds p hp (ZMod p) (RatFunc (ZMod p)) hK L₁.toSubfield hL hKL hT hac
  let := SubfieldInclusionAlgebra hL
  refine ⟨hac, hfun, ?_⟩
  obtain ⟨s, hsE, d, hd1, hd⟩ := frobeniusFixingFiniteExtension_holds p hp (ZMod p) (RatFunc (ZMod p)) hK E hEfin
  have hkeep : ∀ x, s x ∈ L₁.toSubfield ↔ x ∈ L₁.toSubfield := fun x => by
    rw [heq]; exact map_mem_constantExtensionField_iff E hsE x
  obtain ⟨σ, hσ, -⟩ := autInducesDivisorMap_holds p (ZMod p) (RatFunc (ZMod p)) L₁.toSubfield hL
    ⟨hp, hK, hKL, hT, hac, hfun⟩ s hkeep
  refine ⟨p ^ d, σ, ⟨d, hd1, by rw [ringChar_closureConstantField hp]⟩,
    inducedAut_on_constants hL hp s d hd σ hσ (inducedFrobeniusAut_alg hL), ?_⟩
  exact inducedAut_finite_orbit hL s σ hσ (fun x hx => exists_pow_apply_eq_of_mem_constantExtensionField E s hsE d hd (heq ▸ hx))

end G
end PadicSections
