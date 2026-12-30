import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.RationalDifferentialBasis

noncomputable section

open Classical

namespace PadicSections.G.PDivisionDifferential

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.PDivisionStatements PadicSections.G.RationalDifferentialBasis

theorem pDivisionDifferential_of_premises (hLD : PlaceDivisorFirstStatement) (hPv : PlaceDivisorSecondStatement) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hRs : ResidueStatement) : RPd := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L' hSep hLk hrad X hX hflX Y γ hγ hY hdiv
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hDS := linearDescentOfScalar_of_linear_descent hLD
  have hY0 : Y ∈ B.DegreeZeroDivisors Ω C.F := by
    have h1 : B.HDiv.deg (p • X - Y) = 0 := PadicSections.G.ThetaVarieties.LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hγ hdiv
    have h1' : B.degHom Ω C.F (p • X - Y) = 0 := h1
    have h2' : B.degHom Ω C.F X = 0 := hX
    rw [map_sub, map_nsmul, h2', smul_zero, zero_sub, neg_eq_zero] at h1'
    exact h1'
  obtain ⟨w₀, hw₀, hw₀Om⟩ := PadicSections.G.LogarithmicDifferential.exists_dlog_sub_regular_of_p_division hDS hPv hDe2 hp hU C hC Δ L' Y X hY hY0 γ hγ hdiv
  have hde := hDe2 p K k Ω hp hU C hC Δ
  have hdL := (hde.2.2.2 L').2
  have hovr : C.IsSpannedOverSubfield L' (B.LSp Δ.K₀) := by
    have := (hde.2.2.2 L').1 0
    simpa [Cv.nInf] using this
  have hfd : FiniteDimensional Ω (B.LSp Δ.K₀) := (hC.2.1.1 Δ.K₀).1
  have hℓ : C.ℓ Δ.K₀ = C.g := (hRs p K k Ω hp hU C hC Δ).2.2.1
  obtain ⟨h, hhL, hhli, hhspan⟩ := exists_rational_basis_canonical_space Δ L' hovr hfd hℓ
  have hOm0 : Δ.FormsWithBoundedPoles 0 = B.LSp Δ.K₀ := by simp [CoordinateDerivation₂.FormsWithBoundedPoles]
  have hmem : ∀ f ∈ Δ.FormsWithBoundedPoles 0, ∃ c : Fin C.g → Ω, ∑ i, c i • h i = f := by
    intro f hf
    rw [hOm0, ← hhspan] at hf
    exact (Submodule.mem_span_range_iff_exists_fun Ω).1 hf
  obtain ⟨η, hη⟩ := hmem _ hw₀Om
  have hCa := hCa0 p K k Ω hp hU C hC Δ
  have hCah : ∀ j, Δ.CartierOperator p (h j) ∈ Δ.FormsWithBoundedPoles 0 := by
    intro j
    apply hCa.2.2.2.2.1 0 (h j)
    rw [smul_zero, hOm0, ← hhspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using fun j => hmem _ (hCah j)
  let dd : C.F → C.F := fun f => -((⇑Δ.dr)^[p - 1] f)
  have hdd_lin : ∀ (a : Fin C.g → Ω) (f : Fin C.g → C.F) (w : C.F),
      dd (w + ∑ i, a i • f i) = dd w + ∑ i, a i • dd (f i) := by
    intro a f w
    simp only [dd, iter_lin, map_add, map_sum, map_smul, neg_add, smul_neg, Finset.sum_neg_distrib]
  have hddFL : ∀ f ∈ C.FunctionSubfieldOver L', dd f ∈ C.FunctionSubfieldOver L' := fun f hf => neg_mem (iterate_derivation_mem_rationalFunctionField Δ L' hdL (p - 1) f hf)
  have hddh : ∀ j, dd (h j) = ∑ i, (c j i) ^ p • (h i) ^ p := by
    intro j
    rw [show dd (h j) = Δ.CartierOperator p (h j) ^ p from (hCa.1 (h j)).symm, ← hc j, sum_pow_char]
    simp only [smul_pow]
  have hω : Δ.dl γ = w₀ + ∑ i, η i • h i := by rw [hη]; abel
  have hωCa : Δ.CartierOperator p (Δ.dl γ) = Δ.dl γ := (hCa.2.2.2.1 _).2 ⟨γ, hγ, rfl⟩
  have hωp : (Δ.dl γ) ^ p = dd (Δ.dl γ) := by
    have := hCa.1 (Δ.dl γ)
    rw [hωCa] at this
    exact this
  have hkey : ∑ i, (η i ^ p - ∑ j, c j i ^ p * η j) • (h i) ^ p = dd w₀ - w₀ ^ p := by
    have e1 : (Δ.dl γ) ^ p = w₀ ^ p + ∑ i, η i ^ p • (h i) ^ p := by
      rw [hω, add_pow_char, sum_pow_char]; simp only [smul_pow]
    have e2 : dd (Δ.dl γ) = dd w₀ + ∑ i, (∑ j, c j i ^ p * η j) • (h i) ^ p := by
      rw [hω, hdd_lin]
      congr 1
      simp only [hddh, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    have e3 := hωp
    rw [e1, e2] at e3
    simp only [sub_smul, Finset.sum_sub_distrib]
    linear_combination e3
  have hli_p : LinearIndependent Ω (fun i => h i ^ p) := by
    have := linearIndependent_frobenius_pow hp h 1 hhli
    simpa using this
  have hhpL : ∀ i, h i ^ p ∈ C.FunctionSubfieldOver L' := fun i => pow_mem (hhL i) p
  have hb : ∀ i, η i ^ p - ∑ j, c j i ^ p * η j ∈ L' :=
    PadicSections.G.CoefficientMembership₂.coeff_mem hLD hp hU C hC L' _ hhpL hli_p _
      (by rw [hkey]; exact sub_mem (hddFL _ hw₀) (pow_mem hw₀ p))
  have hA : ∀ j i, c j i ^ p ∈ L' := by
    intro j
    exact PadicSections.G.CoefficientMembership₂.coeff_mem hLD hp hU C hC L' _ hhpL hli_p (fun i => c j i ^ p)
      (by rw [← hddh j]; exact hddFL _ (hhL j))
  refine ⟨η, fun i j => c j i ^ p, fun i => η i ^ p - ∑ j, c j i ^ p * η j, fun i j => hA j i, hb,
    fun i => by ring, ?_⟩
  set E := IntermediateField.adjoin K ((L' : Set Ω) ∪ Set.range η) with hE
  have hLE : L' ≤ E := fun x hx => IntermediateField.subset_adjoin K _ (Or.inl hx)
  have hηE : ∀ i, algebraMap Ω C.F (η i) ∈ C.FunctionSubfieldOver E := fun i =>
    Subfield.subset_closure (Or.inr ⟨η i, IntermediateField.subset_adjoin K _ (Or.inr ⟨i, rfl⟩), rfl⟩)
  rw [hω]
  refine add_mem (PadicSections.G.SubfieldDivisorMonotone.rationalFunctionField_mono C hLE hw₀) (sum_mem fun i _ => ?_)
  rw [Algebra.smul_def]
  exact mul_mem (hηE i) (PadicSections.G.SubfieldDivisorMonotone.rationalFunctionField_mono C hLE (hhL i))

end PadicSections.G.PDivisionDifferential
