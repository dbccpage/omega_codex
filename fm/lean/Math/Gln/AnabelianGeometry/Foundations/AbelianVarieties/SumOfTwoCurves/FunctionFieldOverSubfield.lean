import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.EvaluationInjective
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.DependenceOfValues
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.PrescribedValue

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem FunctionFieldOverSubfield.funField {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (L : IntermediateField K Ω)
    (hLtr : Algebra.trdeg K L < Cardinal.aleph0) :
    @B.IsFunField L (C.FunctionSubfieldOver L) _ _ (FunctionAlgebraEvaluation.rationalFunctionsAlgebra C L) := by
  letI := FunctionAlgebraEvaluation.rationalFunctionsAlgebra C L
  have hF : B.IsFunField Ω C.F := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hGv := genericValuesStatement_holds p K k Ω hp hU C hC L
  obtain ⟨P, hP⟩ := hGv.1 hLtr
  obtain ⟨hGp, hIntegrand_simpleReflection_value, -, htr⟩ := hGv.2 P
  have hPsub : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ P.1 := hGp.1 hP
  set φ := FunctionAlgebraEvaluation.evA C hF hΩ L P hPsub with hφ
  have hφinj : Function.Injective φ := FunctionAlgebraEvaluation.ev_inj C hF hΩ L P hPsub hP
  have hφv : ∀ f : C.FunctionSubfieldOver L, φ f = C.vl P f := fun f => rfl
  obtain ⟨t, ht0, htnc⟩ := Cv.exists_nonconstant_of_Md0 C hC
  have htL : t ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl ht0)
  have htP : t ∈ P.1 := hPsub t htL
  obtain ⟨htrans, -⟩ := htr t htL htP htnc
  have htx : Transcendental L (C.vl P t) := htrans.1 hP
  obtain ⟨N, hN⟩ := PadicSections.G.DependentValues.dep_vals C hF hΩ L (placeDivisorFirstStatement_holds p K k Ω hp hU C hC L) P hPsub htL
    htnc htx
  set tF : C.FunctionSubfieldOver L := ⟨t, htL⟩
  set A := adjoin L ({tF} : Set (C.FunctionSubfieldOver L)) with hA
  have hAmap : A.map φ = adjoin L {C.vl P t} := by
    rw [hA, adjoin_map, Set.image_singleton]; rfl
  have hrank : Module.rank A (C.FunctionSubfieldOver L) ≤ N := by
    refine rank_le fun s hs => ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hcA, ⟨i0, hi0⟩, hsum⟩ := hN s (fun i => ((i : C.FunctionSubfieldOver L) : C.F)) (fun i => (i : C.FunctionSubfieldOver L).2)
      (by rw [Fintype.card_coe]; exact hlt)
    have hc' : ∀ i, ∃ a : A, φ (a : C.FunctionSubfieldOver L) = c i := by
      intro i
      have h1 : c i ∈ A.map φ := by rw [hAmap]; exact hcA i
      obtain ⟨a, ha, hae⟩ := (mem_map _).1 h1
      exact ⟨⟨a, ha⟩, hae⟩
    choose c' hc'v using hc'
    have hzero : ∑ i : s, c' i • (i : C.FunctionSubfieldOver L) = 0 := by
      apply hφinj
      rw [map_sum, map_zero, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, ← hc'v i, hφv]
      rfl
    have := (Fintype.linearIndependent_iff.1 hs) c' hzero i0
    apply hi0
    rw [← hc'v i0, this]
    simp
  have : Module.Free A (C.FunctionSubfieldOver L) := Module.Free.of_divisionRing A (C.FunctionSubfieldOver L)
  have hfin : Module.Finite A (C.FunctionSubfieldOver L) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  refine ⟨?_, ⟨tF, ?_, ?_⟩, ?_⟩
  · let b := Module.finBasis A (C.FunctionSubfieldOver L)
    refine ⟨insert tF (Finset.univ.image b), ?_⟩
    rw [eq_top_iff]
    intro e _
    set S := adjoin L ((insert tF (Finset.univ.image b) : Finset (C.FunctionSubfieldOver L)) : Set (C.FunctionSubfieldOver L))
    have hAS : A ≤ S := adjoin_le_iff.2 (by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact subset_adjoin L _ (by simp))
    have hbS : ∀ i, b i ∈ S := fun i => subset_adjoin L _ (by simp)
    rw [← b.sum_repr e]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hAS (b.repr e i).2) (hbS i)
  · intro halg
    apply htx
    have := halg.algHom φ
    simpa [hφv] using this
  · exact Algebra.IsAlgebraic.of_finite A (C.FunctionSubfieldOver L)
  · intro a ha
    have h1 : IsAlgebraic L (φ a) := ha.algHom φ
    have h2 : φ a ∈ C.ptF L P :=
      IntermediateField.subset_adjoin K _ (Or.inr ⟨a, a.2, hPsub a a.2, rfl⟩)
    have h3 := (hIntegrand_simpleReflection_value hP (φ a) h2).2 h1
    refine ⟨⟨φ a, h3⟩, hφinj ?_⟩
    rw [AlgHom.commutes]; rfl

end PadicSections.G.Mv
