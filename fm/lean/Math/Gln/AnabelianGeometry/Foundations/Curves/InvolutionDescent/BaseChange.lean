import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.SubfieldAction

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace SubfieldBaseChange

variable {K k : Type} [Field K] [Field k] [Algebra K k]

open RestrictedSubfieldAction

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
attribute [-instance] IsTopologicalAddTorsor.regularSpace IsTopologicalAddTorsor.t0Space IsTopologicalTorsor.regularSpace IsTopologicalTorsor.t0Space PolynormableSpace.continuousSMul instNontrivialTopologyOfT0SpaceOfNontrivial Ring.HasFiniteQuotients.instFiniteQuotientIdealOfNeZero IsLocalRing.instFiniteQuotientIdealHPowNatMaximalIdealOfIsNoetherianRingOfResidueField instIsMulCommutativeSubtypeMemMinOfIsConcreteLE instIsMulCommutativeSubtypeMemMinOfIsConcreteLE_1 instInfiniteSubtypeMemSubgroupOfIsCyclicOfNontrivial instInfiniteSubtypeMemAddSubgroupOfIsAddCyclicOfNontrivial Matrix.instBorelSpaceOfCountableOfSecondCountableTopology Pi.instCharZero Pi.instExpChar Matrix.instCharZero Matrix.instExpChar Algebra.HasSeparableResidueFieldsAt.isSeparable Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient UniqueFactorizationMonoid.instWfDvdMonoidOfSubsingleton Sigma.isEmpty_fibers CategoryTheory.instIsDiscreteOfSubsingletonOfIsThin CategoryTheory.instLocallySmallOfIsAccessibleCategory in
attribute [local instance 2000] Module.Free.of_divisionRing DivisionSemiring.to_moduleIsTorsionFree FiniteDimensional.finiteDimensional_submodule MeasureTheory.Measure.IsHaarMeasure.sigmaFinite MeasureTheory.Measure.IsAddHaarMeasure.sigmaFinite MeasureTheory.instSFiniteOfSigmaFinite IsTopologicalGroup.regularSpace instR1Space sigmaCompactSpace_of_locallyCompact_secondCountable TopologicalSpace.SecondCountableTopology.to_firstCountableTopology BorelSpace.opensMeasurable Subtype.borelSpace Prod.borelSpace secondCountableTopologyEither_of_right in
theorem base_change (hP : PuP) (𝒯 : T2 K k)
    (hT1 : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T (𝒯.d g c))
    (hk : IsAlgClosed k) (F E Z Z₂ : IntermediateField k 𝒯.T) (hFE : F ≤ E) (hZE : Z ≤ E) (hZ₂F : Z₂ ≤ F)
    (hZ₂Z : Z₂ ≤ Z) (hFf : B.IsFunField k F) (hEf : B.IsFunField k E) (hZf : B.IsFunField k Z)
    (hZ₂f : B.IsFunField k Z₂)
    (hWE : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ E, 𝒯.ρ g w ∈ E) (hWZ : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ Z, 𝒯.ρ g w ∈ Z)
    (hinj : ∀ g : 𝒯.d.ker, (∀ z ∈ Z, 𝒯.ρ g z = z) → ∀ x ∈ E, 𝒯.ρ g x = x)
    (hfinE : Finite (restrictActionHom 𝒯 hT1 E hWE).range) (hfinZ : Finite (restrictActionHom 𝒯 hT1 Z hWZ).range)
    (hfixE : IntermediateField.fixedField (restrictActionHom 𝒯 hT1 E hWE).range = (IntermediateField.inclusion hFE).fieldRange)
    (hfixZ : IntermediateField.fixedField (restrictActionHom 𝒯 hT1 Z hWZ).range = (IntermediateField.inclusion hZ₂Z).fieldRange)
    (z : B.Pic k Z) :
    @Module.finrank F E _ _ (IntermediateField.inclusion hFE).toRingHom.toAlgebra.toModule •
      (ph (IntermediateField.inclusion hFE) (pu (IntermediateField.inclusion hZE) z) -
        pu (IntermediateField.inclusion hZ₂F) (ph (IntermediateField.inclusion hZ₂Z) z)) = 0 := by
  letI := Fintype.ofFinite (restrictActionHom 𝒯 hT1 E hWE).range
  letI := Fintype.ofFinite (restrictActionHom 𝒯 hT1 Z hWZ).range
  obtain ⟨-, -, hcomp1, -, -, -, -⟩ :=
    hP k Z₂ F E hk hZ₂f hFf hEf (IntermediateField.inclusion hZ₂F) (IntermediateField.inclusion hFE)
  obtain ⟨-, -, -, -, hfr, hgalE, -⟩ :=
    hP k F E E hk hFf hEf hEf (IntermediateField.inclusion hFE) (AlgHom.id k E)
  obtain ⟨-, -, hcomp2, -, -, hgalZ, -⟩ :=
    hP k Z₂ Z E hk hZ₂f hZf hEf (IntermediateField.inclusion hZ₂Z) (IntermediateField.inclusion hZE)
  obtain ⟨-, -, -, -, -, -, hpush⟩ :=
    hP k Z E E hk hZf hEf hEf (IntermediateField.inclusion hZE) (AlgHom.id k E)
  have hc : (IntermediateField.inclusion hFE).comp (IntermediateField.inclusion hZ₂F) =
      (IntermediateField.inclusion hZE).comp (IntermediateField.inclusion hZ₂Z) := by
    ext x; rfl
  have hpuE : pu (IntermediateField.inclusion hFE)
      (ph (IntermediateField.inclusion hFE) (pu (IntermediateField.inclusion hZE) z) -
        pu (IntermediateField.inclusion hZ₂F) (ph (IntermediateField.inclusion hZ₂Z) z)) = 0 := by
    rw [map_sub, hgalE _ hfixE]
    have h1 : pu (IntermediateField.inclusion hFE) (pu (IntermediateField.inclusion hZ₂F)
        (ph (IntermediateField.inclusion hZ₂Z) z)) = pu (IntermediateField.inclusion hZE)
        (pu (IntermediateField.inclusion hZ₂Z) (ph (IntermediateField.inclusion hZ₂Z) z)) := by
      rw [← AddMonoidHom.comp_apply, ← hcomp1, hc, hcomp2, AddMonoidHom.comp_apply]
    rw [h1, hgalZ _ hfixZ, map_sum]
    rw [sub_eq_zero]
    symm
    refine sum_eq 𝒯 hT1 E Z hZE hWE hWZ hinj
      (fun γ => B.Pic.push (kaA γ) (pu (IntermediateField.inclusion hZE) z))
      (fun δ => pu (IntermediateField.inclusion hZE) (B.Pic.push (kaA δ) z)) (fun g => ?_)
    exact ((hpush (kaA (restrictActionHom 𝒯 hT1 Z hWZ g)) (kaA (restrictActionHom 𝒯 hT1 E hWE g)) (fun x => rfl)) z
      (pu (IntermediateField.inclusion hZE) z)).1
  rw [← hfr, hpuE, map_zero]

end SubfieldBaseChange

end PadicSections.G.Mv

