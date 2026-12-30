import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.RootRationality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.GenericValues
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisorValuation
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.ConstantRatio
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.AvoidanceLemmas
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.Main

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_rational_generator_principal {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hC : C.IsCurveModel) {L : IntermediateField K Ω} {E : C.Dv} (hE : E ∈ B.Prin Ω C.F)
    (hO : C.IsSpannedOverSubfield L (B.LSp E)) : ∃ ψ ∈ C.FunctionSubfieldOver L, ψ ≠ 0 ∧ B.IsDivOf Ω C.F ψ E := by
  obtain ⟨φ, hφ0, hφ⟩ := hE
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.1
  have hi : φ⁻¹ ∈ B.LSp E :=
    (mem_riemannRochSpace_iff_neg_le_div hC.1 (DivisorOfProductInverse.divOf_inv hφ) E).2 (fun V => by simp)
  have hex : ∃ ψ ∈ (B.LSp E : Set C.F) ∩ C.FunctionSubfieldOver L, ψ ≠ 0 := by
    by_contra hno
    push Not at hno
    have hbot : Submodule.span Ω ((B.LSp E : Set C.F) ∩ C.FunctionSubfieldOver L) = ⊥ :=
      (Submodule.span_eq_bot).2 (fun x hx => hno x hx)
    have : φ⁻¹ ∈ (⊥ : Submodule Ω C.F) := by rw [← hbot, ← hO]; exact hi
    rw [Submodule.mem_bot, inv_eq_zero] at this
    exact hφ0 this
  obtain ⟨ψ, ⟨hψE, hψL⟩, hψ0⟩ := hex
  obtain ⟨Dψ, hDψ⟩ := hdiv ψ hψ0
  have hle := (mem_riemannRochSpace_iff_neg_le_div hC.1 hDψ E).1 hψE
  have hprod : ψ * φ ∈ B.LSp (0 : C.Dv) := by
    refine (mem_riemannRochSpace_iff_neg_le_div hC.1 (DivisorOfProductInverse.divOf_mul hDψ hφ) 0).2 (fun V => ?_)
    have := hle V
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, Finsupp.coe_add, Pi.add_apply]
    omega
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_mem_riemannRochSpace_zero hC.1 hprod
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact mul_ne_zero hψ0 hφ0 hc
  refine ⟨ψ⁻¹, (C.FunctionSubfieldOver L).inv_mem hψL, inv_ne_zero hψ0, ?_⟩
  have e : ψ⁻¹ = algebraMap Ω C.F c⁻¹ * φ := by
    have : ψ = algebraMap Ω C.F c * φ⁻¹ := by rw [← hc]; field_simp
    rw [this, mul_inv, inv_inv, map_inv₀, mul_comm]
  rw [e]
  have hconst : B.IsDivOf Ω C.F (algebraMap Ω C.F c⁻¹) 0 := by
    intro V t ht
    rw [Finsupp.coe_zero, Pi.zero_apply, zpow_zero]
    have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
    have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    have h3 : V.1.valuation (algebraMap Ω C.F c⁻¹) * V.1.valuation (algebraMap Ω C.F c) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
    by_contra hne
    have hlt : V.1.valuation (algebraMap Ω C.F c⁻¹) < 1 := lt_of_le_of_ne h1 hne
    have : V.1.valuation (algebraMap Ω C.F c⁻¹) * V.1.valuation (algebraMap Ω C.F c) < 1 :=
      mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt h2
    rw [h3] at this; exact lt_irrefl _ this
  have := DivisorOfProductInverse.divOf_mul hconst hφ
  rwa [zero_add] at this

theorem rational_divisors_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L₁ L₂ : IntermediateField K Ω} (hle : L₁ ≤ L₂) {D : C.Dv} (hD : D ∈ RationallySpannedDivisors C L₁) : D ∈ RationallySpannedDivisors C L₂ := by
  intro N
  have h := hD N
  unfold Cv.IsSpannedOverSubfield at h ⊢
  refine le_antisymm ?_ (Submodule.span_le.2 (fun x hx => hx.1))
  rw [h]
  refine Submodule.span_mono ?_
  intro x hx
  refine ⟨?_, FL_le_FL_of_le₂ C hle hx.2⟩
  rw [← h]; exact hx.1

theorem rational_place_of_mem_support (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : T.M} {D : C.Dv} {e : T.M → C.F}
    {c : C.CurvePlace₂ → T.M → Ωˣ} (he : Kvc C T π a D e c) (heL : ∀ b, T.IsFixedOverSubfield L b → e b ∈ C.FunctionSubfieldOver L)
    {V : C.CurvePlace₂} (hV : D V ≠ 0) : C.IsRationalPointOver L V := by
  have : IsAlgClosed L := hL.1
  have hk0L : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
  obtain ⟨b, hbk, hb⟩ := hT.o11 {y, y + a} {1} (by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    exact fun hd => hp.not_dvd_one (by exact_mod_cast hd))
  have nb : T.ϑ (y + b) ≠ 0 := by simpa using hb y (by simp) 1 (by simp)
  have nab : T.ϑ (y + a + b) ≠ 0 := by simpa using hb (y + a) (by simp) 1 (by simp)
  have fb : T.IsFixedOverSubfield L b := fixed_of_fixed_baseField hk0L hbk
  by_cases hg : C.IsGenericPointOver L V
  · exact absurd (divisor_apply_eq_zero_of_theta_ne_zero p K k Ω hp hU C hC T π hg he hy.symm nb nab (heL b fb)) hV
  refine (placeDivisorSecondStatement_holds p K k Ω hp hU C hC L V).2 (fun f hf hfV => ?_)
  refine PadicSections.G.GreedyPointAvoidance.mem_of_alg L _ ?_
  exact ((genericValuesStatement_holds p K k Ω hp hU C hC L).2 V).2.2.1 hg _
    (placeValue_mem_ptF C L V f (Subfield.subset_closure (Or.inl hf)) hfV)

theorem mem_addSubgroup_of_support_rational {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (G : AddSubgroup C.Dv) (hG : ∀ V : C.CurvePlace₂, C.IsRationalPointOver L V → C.pnt V ∈ G)
    {D : C.Dv} (hD : ∀ V ∈ D.support, C.IsRationalPointOver L V) : D ∈ G := by
  rw [← Finsupp.sum_single D]
  unfold Finsupp.sum
  refine AddSubgroup.sum_mem _ (fun V hV => ?_)
  have : Finsupp.single V (D V) = D V • C.pnt V := by
    unfold Cv.pnt; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact AddSubgroup.zsmul_mem _ (hG V (hD V hV)) _

theorem qa_le_of_fx (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : T.M}
    (fa : T.IsFixedOverSubfield L a) : SectionRatioField₂ (k0 K k Ω) T a ≤ L := by
  have hk0L : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hflL : T.fl a ≤ L :=
    PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T L ((Products₂.c0 p K k Ω hp hU).2.1 L hL).2 hT.o5f fa
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro x (hx | ⟨n, A, f, f', hn, hA, hf, hf', hne, rfl⟩)
  · exact hk0L hx
  obtain ⟨B, hB, hBs, hBa⟩ :=
    (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hk0).2.2.2 n A {a} hn hA
  have hd : T.ThetaTranslateProduct B a ≠ 0 := hBa a (by simp)
  have r1 := ((hf B hB hBs).1 a hd).1
  have r2 := ((hf' B hB hBs).1 a hd).1
  have hsup : k0 K k Ω ⊔ T.fl a ≤ L := sup_le hk0L hflL
  have e : f a / f' a = (f a / T.ThetaTranslateProduct B a) / (f' a / T.ThetaTranslateProduct B a) := by field_simp
  rw [e]
  exact L.div_mem (hsup r1) (hsup r2)

end PadicSections.G.Mv
