import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.GenericPointsIndependent
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.GenericPair
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.ActionOnPlaces

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section E6D

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem GenericPairOnTwoCurves.generic_second_over_closure (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω} (hC₁ : C₁.IsCurveModel)
    (hC₂ : C₂.IsCurveModel) {P₁ : C₁.CurvePlace₂} {P₂ : C₂.CurvePlace₂} (hG : G2 C₁ C₂ (k0 K k Ω) P₁ P₂)
    (L : IntermediateField K Ω) (hle : C₁.ptF (k0 K k Ω) P₁ ≤ L)
    (halg : ∀ a ∈ L, IsAlgebraic (C₁.ptF (k0 K k Ω) P₁) a) : C₂.IsGenericPointOver L P₂ := by
  obtain ⟨t₁, ht₁0, ht₁c⟩ := Cv.exists_nonconstant_of_Md0 C₁ hC₁
  obtain ⟨t₂, ht₂0, ht₂c⟩ := Cv.exists_nonconstant_of_Md0 C₂ hC₂
  have hk1 : k0 K k Ω ≤ C₁.ptF (k0 K k Ω) P₁ := le_pointField₄ C₁ _ P₁
  have hk2 : k0 K k Ω ≤ C₂.ptF (k0 K k Ω) P₂ := le_pointField₄ C₂ _ P₂
  have hG1 : C₁.IsGenericPointOver (k0 K k Ω) P₁ := generic_place_anti C₁ hk2 P₁ hG.2
  have ht1 : t₁ ∈ P₁.1 := RationalPointLift.base_function_mem_generic_place hp hU hC₁ hG1 ht₁0
  have ht2 : t₂ ∈ P₂.1 := RationalPointLift.base_function_mem_generic_place hp hU hC₂ hG.1 ht₂0
  have hx : Transcendental (k0 K k Ω) (C₂.vl P₂ t₂) :=
    (RationalPointLift.gpT hp hU hC₂ _ P₂ ht₂0 ht₂c ht2).mp hG.1
  have hy : Transcendental (C₂.ptF (k0 K k Ω) P₂) (C₁.vl P₁ t₁) :=
    (RationalPointLift.gpT hp hU hC₁ _ P₁ ht₁0 ht₁c ht1).mp hG.2
  have hy1 : C₁.vl P₁ t₁ ∈ C₁.ptF (k0 K k Ω) P₁ := RationalPointLift.value_mem_pointField₂ _ P₁ ht₁0 ht1
  have hA := (((genericValuesStatement_holds p K k Ω hp hU C₁ hC₁ (k0 K k Ω)).2 P₁).2.2.2 t₁
    (Subfield.subset_closure (Or.inl ht₁0)) ht1 ht₁c).2
  have hL' : ∀ a ∈ L, IsAlgebraic (IntermediateField.adjoin (k0 K k Ω) {C₁.vl P₁ t₁}) a := by
    intro a ha
    let M₁ : IntermediateField (k0 K k Ω) Ω := IntermediateField.extendScalars hk1
    have hAM : IntermediateField.adjoin (k0 K k Ω) {C₁.vl P₁ t₁} ≤ M₁ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hy1
    exact AlgebraicTranscendentalTransfer.alg_down hAM (fun b hb => hA b hb) (show IsAlgebraic M₁ a from halg a ha)
  have hkL : k0 K k Ω ≤ L := hk1.trans hle
  have hxL := TranscendentalExchangeSymmetry.sym (k0 K k Ω) (C₂.ptF (k0 K k Ω) P₂) L (C₂.vl P₂ t₂) (C₁.vl P₁ t₁) hk2
    (RationalPointLift.value_mem_pointField₂ _ P₂ ht₂0 ht2) hkL (hle hy1) hx hy hL'
  exact (RationalPointLift.gpT hp hU hC₂ L P₂ ht₂0 ht₂c ht2).mpr hxL

theorem GenericPairOnTwoCurves.generic_first_over_closure (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω} (hC₁ : C₁.IsCurveModel)
    {P₁ : C₁.CurvePlace₂} {P₂ : C₂.CurvePlace₂} (hG : G2 C₁ C₂ (k0 K k Ω) P₁ P₂)
    (L : IntermediateField K Ω) (hle : C₂.ptF (k0 K k Ω) P₂ ≤ L)
    (halg : ∀ a ∈ L, IsAlgebraic (C₂.ptF (k0 K k Ω) P₂) a) : C₁.IsGenericPointOver L P₁ := by
  obtain ⟨t, ht0, htc⟩ := Cv.exists_nonconstant_of_Md0 C₁ hC₁
  have hk2 : k0 K k Ω ≤ C₂.ptF (k0 K k Ω) P₂ := le_pointField₄ C₂ _ P₂
  have hG1 : C₁.IsGenericPointOver (k0 K k Ω) P₁ := generic_place_anti C₁ hk2 P₁ hG.2
  have ht1 : t ∈ P₁.1 := RationalPointLift.base_function_mem_generic_place hp hU hC₁ hG1 ht0
  have hy : Transcendental (C₂.ptF (k0 K k Ω) P₂) (C₁.vl P₁ t) :=
    (RationalPointLift.gpT hp hU hC₁ _ P₁ ht0 htc ht1).mp hG.2
  exact (RationalPointLift.gpT hp hU hC₁ L P₁ ht0 htc ht1).mpr (AlgebraicTranscendentalTransfer.transc_up hle halg hy)

theorem GenericPairOnTwoCurves.lift_fixes_functions_of_fixes_base {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {L : IntermediateField K Ω}
    (hσ : ∀ c ∈ L, σ c = c) : ∀ f ∈ C.FunctionSubfieldOver L, (C.lift σ).σ f = f := by
  intro f hf
  have hle : C.FunctionSubfieldOver L ≤ ((C.lift σ).σ.toRingHom).eqLocusField (RingHom.id C.F) := by
    refine (Subfield.closure_le).mpr ?_
    rintro g (hg | ⟨c, hc, rfl⟩)
    · exact (hC.2.2.2.2.2.2.1 σ).2 g hg
    · show (C.lift σ).σ (algebraMap Ω C.F c) = algebraMap Ω C.F c
      rw [(hC.2.2.2.2.2.2.1 σ).1 c, hσ c hc]
  exact hle hf

theorem GenericPairOnTwoCurves.fixes_pointField_of_fixes_point {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {L : IntermediateField K Ω}
    (hσ : ∀ c ∈ L, σ c = c) {Q : C.CurvePlace₂} (hQ : C.gp σ Q = Q) : ∀ a ∈ C.ptF L Q, σ a = a := by
  have hst : ∀ b : Ω, σ b = b → b ∈ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    intro b hb
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (Ω ≃ₐ[K] Ω) b :=
      (Subgroup.zpowers_le).mpr (by rw [MulAction.mem_stabilizer_iff]; exact hb)
    have := hle hτ
    rw [MulAction.mem_stabilizer_iff] at this
    exact this
  have hle : C.ptF L Q ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    refine (IntermediateField.adjoin_le_iff).mpr ?_
    rintro b (hb | ⟨f, hf, hfQ, rfl⟩)
    · exact hst b (hσ b hb)
    · refine hst _ ?_
      have e := PadicSections.G.GaloisLiftValuation.vl_gp_eq_of_lift_fixed C σ (hC.2.2.2.2.2.2.1 σ).1 Q (GenericPairOnTwoCurves.lift_fixes_functions_of_fixes_base hC σ hσ f hf)
      rw [hQ] at e
      exact e.symm
  intro a ha
  have h := hle ha
  rw [IntermediateField.mem_fixedField_iff] at h
  exact h σ (Subgroup.mem_zpowers σ)

theorem GenericPairOnTwoCurves.rad (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (N : IntermediateField K Ω)
    (hN : Algebra.trdeg K N < Cardinal.aleph0) (a : Ω)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ N, σ c = c) → σ a = a) : ∃ e : ℕ, a ^ p ^ e ∈ N := by
  have hC0 := PadicSections.G.Products₂.c0 p K k Ω hp hU
  obtain ⟨L, hL, hle, halg⟩ := hC0.2.2.1 N N hN hN
  have haL : a ∈ L := (hC0.2.1 L hL).2 a fun σ hσ => hfix σ fun c hc => hσ c (hle ((le_sup_left : N ≤ N ⊔ N) hc))
  have ha : IsAlgebraic N a := by
    have := halg a haL
    rwa [sup_idem] at this
  have : CharP K p := hU.1
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  obtain ⟨n, g, hg, hgf⟩ :=
    Polynomial.exists_separable_of_irreducible p (minpoly.irreducible ha.isIntegral) hp.ne_zero
  have hroot : Polynomial.aeval (a ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hgf, minpoly.aeval]
  have hsep : IsSeparable N (a ^ p ^ n) := Polynomial.Separable.of_dvd hg (minpoly.dvd N _ hroot)
  refine ⟨n, hC0.2.2.2 N _ (fun σ hσ => ?_) hsep⟩
  rw [map_pow, hfix σ hσ]

theorem GenericPairOnTwoCurves.inter (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {P : C.CurvePlace₂}
    {L₁ L₂ : IntermediateField K Ω} (hL₂ : IsAlgClosedFiniteTrdeg L₂) (hle : C.ptF (k0 K k Ω) P ≤ L₁)
    (halg : ∀ a ∈ L₁, IsAlgebraic (C.ptF (k0 K k Ω) P) a) (hP : C.IsGenericPointOver L₂ P) {a : Ω}
    (ha₁ : a ∈ L₁) (ha₂ : a ∈ L₂) : a ∈ k0 K k Ω := by
  by_contra hna
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (PadicSections.G.Products₂.c0 p K k Ω hp hU).1
  have hx : Transcendental (k0 K k Ω) a := fun h => hna (AlgebraicTranscendentalTransfer.mem_of_alg _ hk0.1 h)
  have hk2 : k0 K k Ω ≤ L₂ := PadicSections.G.ThetaMultiplierRationality.k0_le hU L₂ hL₂
  have hk1 : k0 K k Ω ≤ C.ptF (k0 K k Ω) P := le_pointField₄ C _ P
  obtain ⟨t, ht0, htc⟩ := Cv.exists_nonconstant_of_Md0 C hC
  have hGk : C.IsGenericPointOver (k0 K k Ω) P := generic_place_anti C hk2 P hP
  have htP : t ∈ P.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hGk ht0
  have hy : Transcendental L₂ (C.vl P t) := (RationalPointLift.gpT hp hU hC L₂ P ht0 htc htP).mp hP
  have hy1 : C.vl P t ∈ C.ptF (k0 K k Ω) P := RationalPointLift.value_mem_pointField₂ _ P ht0 htP
  have hA := (((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 P).2.2.2 t
    (Subfield.subset_closure (Or.inl ht0)) htP htc).2
  have hL' : ∀ b ∈ L₁, IsAlgebraic (IntermediateField.adjoin (k0 K k Ω) {C.vl P t}) b := by
    intro b hb
    let M₁ : IntermediateField (k0 K k Ω) Ω := IntermediateField.extendScalars hk1
    have hAM : IntermediateField.adjoin (k0 K k Ω) {C.vl P t} ≤ M₁ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hy1
    exact AlgebraicTranscendentalTransfer.alg_down hAM (fun c hc => hA c hc) (show IsAlgebraic M₁ b from halg b hb)
  have hxL := TranscendentalExchangeSymmetry.sym (k0 K k Ω) L₂ L₁ a (C.vl P t) hk2 ha₂ (hk1.trans hle) (hle hy1) hx hy hL'
  exact hxL (isAlgebraic_algebraMap (⟨a, ha₁⟩ : L₁))

end E6D

end PadicSections.G.Mv
