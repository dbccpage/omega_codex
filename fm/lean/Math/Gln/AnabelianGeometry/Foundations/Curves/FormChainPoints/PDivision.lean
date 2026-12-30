import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivisionStatements
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.SubfieldDivisorMonotone

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FamilyStatements PadicSections.G.PDivisionStatements

theorem rationalFunctionField_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L E : IntermediateField K Ω} (h : L ≤ E) : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver E := by
  unfold Cv.FunctionSubfieldOver
  apply Subfield.closure_mono
  apply Set.union_subset_union_right
  exact Set.image_mono (fun x hx => h hx)

theorem gl_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L E : IntermediateField K Ω} (h : L ≤ E) {D : C.Dv} (hD : D ∈ RationallySpannedDivisors C L) : D ∈ RationallySpannedDivisors C E := by
  intro N
  have h1 := hD N
  unfold Cv.IsSpannedOverSubfield at h1 ⊢
  apply le_antisymm
  · conv_lhs => rw [h1]
    apply Submodule.span_mono
    exact Set.inter_subset_inter_right _ (rationalFunctionField_mono C h)
  · rw [Submodule.span_le]
    exact Set.inter_subset_left

theorem pDivisionFieldPowerBound_of_parts (hDe : DerivationStatement) (hRa : PlaceDivisorFifthStatement) (hCd : CurveDerivationStatementB) (hd : RPd) (hf : RPf) : PDivisionFieldPowerBound := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L' hSep hLk hrad X hX hflX hflpX a ha
  obtain ⟨Δ⟩ := hDe p K k Ω hp hU C hC
  obtain ⟨G, hG1, -, hG3⟩ := hRa p K k Ω hp hU C hC L'
  have hpX : p • X ∈ B.DegreeZeroDivisors Ω C.F := AddSubgroup.nsmul_mem _ hX p
  obtain ⟨y, hy, hyG⟩ := ((hG3 (p • X) hpX).1).1 hflpX
  obtain ⟨f, hf0, hfy⟩ := hy
  have hY : p • X + y ∈ RationallySpannedDivisors C L' := (hG1 _).1 hyG
  have hdiv : B.IsDivOf Ω C.F f⁻¹ (p • X - (p • X + y)) := by
    have e : p • X - (p • X + y) = -y := by abel
    rw [e]
    intro V t ht
    rw [map_inv₀, hfy V t ht, Finsupp.neg_apply, zpow_neg]
  obtain ⟨η, A, b, hA, hb, hη, hdl⟩ :=
    hd p K k Ω hp hU C hC Δ L' hSep hLk hrad X hX hflX (p • X + y) f⁻¹ (inv_ne_zero hf0) hY hdiv
  set E := IntermediateField.adjoin K ((L' : Set Ω) ∪ Set.range η) with hE
  have hLE : L' ≤ E := fun x hx => IntermediateField.subset_adjoin K _ (Or.inl hx)
  have hap : a ^ p ∈ E :=
    hCd p K k Ω hp hU C hC Δ E f⁻¹ (p • X + y) X hdiv (inv_ne_zero hf0) (gl_mono C hLE hY) hX hdl a ha
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have := hf p K Ω hp inferInstance L' hSep C.g η A b hA hb hη (a ^ p) hap
  rw [pow_succ, mul_comm, pow_mul]
  exact this

end PadicSections.G.SubfieldDivisorMonotone
