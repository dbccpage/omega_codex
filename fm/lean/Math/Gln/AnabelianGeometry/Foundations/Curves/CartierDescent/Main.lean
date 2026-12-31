import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierDescent.SpanOfPowers
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section

open Classical

namespace PadicSections.G.LogDerivInverseDivisor

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.KernelAndRootSpanning PadicSections.G.FrobeniusSpanRoots PadicSections.G.SpanOfPthPowers

theorem gl_neg (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (E : IntermediateField K Ω) (Y : C.Dv)
    (hY : Y ∈ RationallySpannedDivisors C E) : -Y ∈ RationallySpannedDivisors C E := by
  obtain ⟨G, hG, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC E
  exact (hG (-Y)).1 (G.neg_mem ((hG Y).2 hY))

theorem dlog_inv₅ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (g : C.F)
    (hg : g ≠ 0) : Δ.dl g⁻¹ = -Δ.dl g := by
  unfold CoordinateDerivation₂.dl
  have h : Δ.dr (g * g⁻¹) = 0 := by rw [mul_inv_cancel₀ hg, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination h

theorem cartierDescent_of_kernel (hDe2 : DerivationStatementTwo) (hK : KernelSpannedOverSubfield) (hP : LogDerivSolutionsArePthPowerMultiples) (hB : PthRootSpanRiemannRoch) : CurveDerivationStatementB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ E g' Y Y' hdiv hg hY hY' hdl a ha
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of K Ω
  have : CharP C.F p := charP_of K C.F
  have hD := hDe2 p K k Ω hp hU C hC Δ
  have hd0 := hD.1
  have hdE : ∀ (E : IntermediateField K Ω), ∀ f ∈ C.FunctionSubfieldOver E, Δ.dr f ∈ C.FunctionSubfieldOver E :=
    fun E => (hD.2.2.2 E).2
  suffices hle : C.fl Y' ≤ rt p hp E from hle ha
  refine ((curveWithFormSixthStatement_holds p K k Ω hp hU C hC (rt p hp E) Y' hY').2).2 ?_
  have e1 : C.nInf (3 * (C.g : ℤ) - C.rX Y') - Y' = -Y' + C.nInf (3 * (C.g : ℤ) - C.rX Y') := by
    abel
  have hUX : C.RiemannRochProductSpace Y' = B.LSp (Y' + C.nInf (C.rX Y')) *
      B.LSp (-Y' + C.nInf (3 * (C.g : ℤ) - C.rX Y')) := by
    unfold Cv.RiemannRochProductSpace; rw [e1]
  have hA := span_pow hK hP p K k Ω hp hU C hC Δ hd0 hdE E g' Y Y' (C.rX Y') hdiv hg hY hdl
  have hdiv' : B.IsDivOf Ω C.F g'⁻¹ (p • (-Y') - (-Y)) := by
    intro V t ht
    have e2 : p • (-Y') - (-Y) = -(p • Y' - Y) := by rw [smul_neg]; abel
    rw [map_inv₀, hdiv V t ht, e2, Finsupp.neg_apply, zpow_neg]
  have hdl' : Δ.dl g'⁻¹ ∈ C.FunctionSubfieldOver E := by
    rw [dlog_inv₅ Δ g' hg]; exact (C.FunctionSubfieldOver E).neg_mem hdl
  have hB' := span_pow hK hP p K k Ω hp hU C hC Δ hd0 hdE E g'⁻¹ (-Y) (-Y')
    (3 * (C.g : ℤ) - C.rX Y') hdiv' (inv_ne_zero hg) (gl_neg p K k Ω hp hU C hC E Y hY) hdl'
  apply le_antisymm _ (Submodule.span_le.2 Set.inter_subset_left)
  rw [hUX]
  refine (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (hA ha) (hB' hb)).trans ?_
  rw [Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro x ⟨e, he, e', he', rfl⟩
  refine ⟨?_, ?_⟩
  · exact Submodule.mul_mem_mul he.1 he'.1
  · refine hB p K k Ω hp hU C hC E (rt p hp E) (mem_pthRootField_iff p hp E) (e * e') ?_ ?_
    · have h3 := RiemannRochSpaceMul.riemannRochSpace_mul_mem he.1 he'.1
      convert h3 using 2
      ext V
      simp only [Cv.nInf, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have h1 : g' * e ^ p ∈ C.FunctionSubfieldOver E := he.2
      have h2 : g'⁻¹ * e' ^ p ∈ C.FunctionSubfieldOver E := he'.2
      have e3 : (e * e') ^ p = (g' * e ^ p) * (g'⁻¹ * e' ^ p) := by
        rw [mul_pow]; field_simp
      rw [e3]; exact (C.FunctionSubfieldOver E).mul_mem h1 h2

end PadicSections.G.LogDerivInverseDivisor
