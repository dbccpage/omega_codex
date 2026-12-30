import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.GenericDerivations
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.LocalStatement
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.BaseFunctionsMain
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.SpecializationStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Uniformizers
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.VanishingStatement
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.RationalPrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem vl_sub_of_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f g : C.F) (hf : f ∈ V.1) (hg : g ∈ V.1) :
    C.vl V (f - g) = C.vl V f - C.vl V g := by
  have := PlaceValueLinearity.value_add₂ C hF V (f - g) g (sub_mem hf hg) hg
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem localLiftIdentity_of_localEquationProperties (hKa0 : KodairaSpencerStatement) (hDe2 : DerivationStatementTwo) (hAv0 : LocalEquationProperties) (hAR2 : DerivationReductionSpecialization) (hLeR : LocalEquationAuxiliaryC) :
    LocalLiftIdentity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X A D δ x δ' x' hGX hXb hD hLf hx hKp
    hLf' hx' hKp' hA h hh ζ hζ
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF' : B.IsFunField Ω C'.F := hC'.1
  have hbaseC := PadicSections.V.CBaseT_base Ω C.F hC.1
  obtain ⟨D', d', Λ, Λ₀, hD'1, hd'1, hD'2, hd'2, hΛ, hΛ₀, hΛδ, hΛ₀0, hKpΛ, hKpΛ₀, hAk, hIsA⟩ :=
    exists_generic_derivations_and_lifts hKa0 hDe2 hAv0 hp hU C hC Δ C' hC' Δ' P hP X A D δ x δ' hXb hD hLf hx hKp hLf' hA h hh
  set E := C'.ptF ⊥ P with hE
  have hbE : C.FunctionSubfieldOver ⊥ ≤ C.FunctionSubfieldOver E := FL_mono₂ C bot_le
  have hxE : x ∈ C.FunctionSubfieldOver E := hbE hx
  have hhE : (h : C.F) ∈ C.FunctionSubfieldOver E := hbE hh
  have hhk : (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) := FL_mono₂ C bot_le hh
  obtain ⟨γ₁, hγ₁⟩ := hAv0.1 p K k Ω hp hU C hC E X hXb
  have ha₀E : Δ.av Λ x X γ₁ h ∈ E :=
    hAv0.2.2.2 p K k Ω hp hU C hC Δ E D' Λ x h X hD'1 hΛ hxE hKpΛ h.2 hXb hhE γ₁ hγ₁
  have hregk : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hP
  have hGp : C'.IsGenericPointOver ⊥ P := ((genericValuesStatement_holds p K k Ω hp hU C' hC' ⊥).2 P).1.2
    (fun f hf => hregk f (FL_mono₂ C' bot_le hf))
  obtain ⟨⟨F, ⟨hF, hFv⟩, -⟩, -⟩ := ((genericValuesStatement_holds p K k Ω hp hU C' hC' ⊥).2 P).2.1 hGp _ ha₀E
  have hinf : Infinite (E ⊓ k0 K k Ω : IntermediateField K Ω) := by
    haveI := infinite_of_isSepClosed hK
    refine Infinite.of_injective (fun c : K => (⟨algebraMap K Ω c,
      ⟨E.algebraMap_mem c, (k0 K k Ω).algebraMap_mem c⟩⟩ : (E ⊓ k0 K k Ω : IntermediateField K Ω))) ?_
    intro c d hcd
    exact (algebraMap K Ω).injective (congrArg Subtype.val hcd)
  refine ⟨hAk, F, hF, fun U s u' rd' rp' hs hR' hPU => ?_⟩
  obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC s hs
  set ξU := (Finsupp.single C'.inf x') U with hξU
  have hξUb : ξU ∈ C'.FunctionSubfieldOver ⊥ := by
    rw [hξU, Finsupp.single_apply]; split_ifs; exacts [hx', zero_mem _]
  have hξUk : ξU ∈ C'.FunctionSubfieldOver (k0 K k Ω) := FL_mono₂ C' bot_le hξUb
  set c := C'.vl P ξU with hc
  have hcE : c ∈ E := IntermediateField.subset_adjoin K _ (Or.inr ⟨ξU, hξUb, hregk _ hξUk, rfl⟩)
  have hcFE : algebraMap Ω C.F c ∈ C.FunctionSubfieldOver E := Subfield.subset_closure (Or.inr ⟨c, hcE, rfl⟩)
  set DU : Ω → Ω := fun a => D' a - c * d' a with hDU
  set ΛU : C.F → C.F := fun f => Λ f - algebraMap Ω C.F c * Λ₀ f with hΛU
  have hDerU : DerOn E.toSubfield DU := by
    intro a ha b hb
    refine ⟨sub_mem (hD'1 a ha a ha).1 (mul_mem hcE (hd'1 a ha a ha).1), ?_, ?_⟩
    · simp only [hDU, (hD'1 a ha b hb).2.1, (hd'1 a ha b hb).2.1]; ring
    · simp only [hDU, (hD'1 a ha b hb).2.2, (hd'1 a ha b hb).2.2]; ring
  have hLfU : IsDerivationLiftToFunctions C E DU ΛU := by
    refine ⟨fun a ha b hb => ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
    · exact sub_mem (hΛ.1 a ha a ha).1 (mul_mem hcFE (hΛ₀.1 a ha a ha).1)
    · simp only [hΛU, (hΛ.1 a ha b hb).2.1, (hΛ₀.1 a ha b hb).2.1]; ring
    · simp only [hΛU, (hΛ.1 a ha b hb).2.2, (hΛ₀.1 a ha b hb).2.2]; ring
    · simp only [hΛU, hDU, hΛ.2 a ha, hΛ₀.2 a ha, map_sub, map_mul]
  have hKpU : Δ.IsPolarPartOfDerivation E ΛU (Finsupp.single C.inf x) := by
    intro V f hf hfV
    have h1 := hKpΛ V f hf hfV
    have h2 := hKpΛ₀ V f hf hfV
    simp only [Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul, sub_zero] at h2
    have : ΛU f - (Finsupp.single C.inf x) V * Δ.dr f =
        (Λ f - (Finsupp.single C.inf x) V * Δ.dr f) - algebraMap Ω C.F c * Λ₀ f := by
      simp only [hΛU]; ring
    rw [this]
    exact sub_mem h1 (V.1.mul_mem _ _ (V.2.1 c) h2)
  have hR6 := hR'.2.2.2.2.2.1
  have hR4 := hR'.2.2.2.1
  have hR8 := hR'.2.2.2.2.2.2.2.1
  have hkeep : ∀ a ∈ E, a ∈ s.w → DU a ∈ s.w := by
    intro a ha haw
    obtain ⟨⟨g, ⟨hg, rfl⟩, -⟩, -⟩ := ((genericValuesStatement_holds p K k Ω hp hU C' hC' ⊥).2 P).2.1 hGp _ ha
    have hgk : g ∈ C'.FunctionSubfieldOver (k0 K k Ω) := FL_mono₂ C' bot_le hg
    have hgU : g ∈ (rp' P).1 := by
      by_contra hgn
      have hg0 : g ≠ 0 := fun h0 => hgn (h0 ▸ (rp' P).1.zero_mem)
      have hvg : 1 < (rp' P).1.valuation g := by
        rw [← not_le, (rp' P).1.valuation_le_one_iff]; exact hgn
      have hvi : (rp' P).1.valuation g⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvg
      have hgi : g⁻¹ ∈ (rp' P).1 := ((rp' P).1.valuation_le_one_iff _).1 hvi.le
      have hgik : g⁻¹ ∈ C'.FunctionSubfieldOver (k0 K k Ω) := inv_mem hgk
      obtain ⟨hu, hrd⟩ := hR4 _ hgik
      obtain ⟨-, hTo⟩ := hR8 ⟨g⁻¹, hu⟩ (rp' P) (fun z hz => (hR6 z _ hgik (hz ▸ hgi)).1)
      have h1 := hTo P rfl
      simp only [hrd] at h1
      have hv0 : C'.vl (rp' P) g⁻¹ = 0 := by
        apply PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃
        rw [map_zero, sub_zero]; exact hvi
      rw [hv0] at h1
      obtain ⟨hw, hρ⟩ := h1
      have hprod : C'.vl P g * C'.vl P g⁻¹ = 1 := by
        rw [← PlaceValueLinearity.value_mul₃ C' hF' P _ _ (hregk g hgk) (hregk _ hgik), mul_inv_cancel₀ hg0,
          ← map_one (algebraMap Ω C'.F), PlaceValueLinearity.value_algebraMap₃]
      have e : (⟨C'.vl P g, haw⟩ : s.w) * ⟨C'.vl P g⁻¹, hw⟩ = 1 := Subtype.ext hprod
      have := congrArg s.ρ e
      rw [map_mul, hρ, mul_zero, map_one] at this
      exact zero_ne_one this
    have hθ := hKp' (rp' P) g hg hgU
    have hdg : Δ'.dr g ∈ C'.FunctionSubfieldOver ⊥ := ((hDe2 p K k Ω hp hU C' hC' Δ').2.2.2 ⊥).2 g hg
    have hδg : δ' g ∈ C'.FunctionSubfieldOver ⊥ := (hLf'.1 g hg g hg).1
    have hθb : δ' g - (Finsupp.single C'.inf x') (rp' P) * Δ'.dr g ∈ C'.FunctionSubfieldOver ⊥ :=
      sub_mem hδg (mul_mem (by rw [Finsupp.single_apply]; split_ifs; exacts [hx', zero_mem _]) hdg)
    have hθk := FL_mono₂ C' (bot_le : (⊥ : IntermediateField K Ω) ≤ k0 K k Ω) hθb
    have hw := (hR6 P _ hθk hθ).2
    have hDUa : DU (C'.vl P g) = C'.vl P (δ' g - (Finsupp.single C'.inf x') (rp' P) * Δ'.dr g) := by
      rw [hPU] at hθ ⊢
      simp only [hDU, hD'2 g hg, hd'2 g hg]
      rw [vl_sub_of_mem C' hF' P _ _ (hregk _ (FL_mono₂ C' bot_le hδg))
        (P.1.mul_mem _ _ (hregk _ hξUk) (hregk _ (FL_mono₂ C' bot_le hdg))),
        PlaceValueLinearity.value_mul₃ C' hF' P _ _ (hregk _ hξUk) (hregk _ (FL_mono₂ C' bot_le hdg))]
    rw [hDUa]; exact hw
  have hF0u : ∀ f ∈ C.F₀, ΛU f ∈ u := by
    intro f hf
    have hfb : f ∈ C.FunctionSubfieldOver ⊥ := Subfield.subset_closure (Or.inl hf)
    have : ΛU f = δ f := by simp only [hΛU, hΛδ f hfb, hΛ₀0 f hfb, mul_zero, sub_zero]
    rw [this]
    exact (hR.2.2.2.1 _ (FL_mono₂ C bot_le (hLf.1 f hfb f hfb).1)).1
  have hku := derivationLiftBaseFunctions_of_hypothesis placeDivisorFirstStatement_holds p K k Ω hp hU C hC s u rd rp hs hR E DU ΛU hDerU hkeep hLfU hF0u
  have hPtk : C.IsRationalPointOver (k0 K k Ω) C.inf :=
    (placeDivisorSecondStatement_holds p K k Ω hp hU C hC (k0 K k Ω) C.inf).2 fun f hf hfV =>
      (bot_le : (⊥ : IntermediateField K Ω) ≤ _) ((placeDivisorSecondStatement_holds p K k Ω hp hU C hC ⊥ C.inf).1
        hC.2.2.2.2.2.2.2.1 f hf hfV)
  have hrpi : rp C.inf = C.inf := by
    refine ((JacobianConstruction.j8 p K k Ω hp hU C hC s u rd rp hs hR).1 C.inf C.inf).2 fun f hf hfV =>
      ⟨hfV, ?_⟩
    obtain ⟨c', hc', hcv⟩ := hPtk.2 f hf hfV
    rw [PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C C.inf f c' hcv]
    exact hs c' hc'
  obtain ⟨γU, hγUE, hγUu, hγUord⟩ := hLeR p K k Ω hp hU C hC s u rd rp hs hR E X hXb {C.inf} hinf
  have hγU0 : γU ≠ 0 := by intro h0; rw [h0, map_zero] at hγUu; exact zero_ne_one hγUu
  set f := γU⁻¹ with hfdef
  have hf0 : f ≠ 0 := inv_ne_zero hγU0
  have hfE : f ∈ C.FunctionSubfieldOver E := inv_mem hγUE
  obtain ⟨Yf, hYf⟩ := hbaseC.2.2.1 f hf0
  have hoff : ∀ z, rp z = C.inf → (X + Yf) z = 0 := by
    intro z hz
    obtain ⟨τ, hτ⟩ := hbaseC.2.1 z
    have h1 := hγUord z (by rw [hz]; exact Finset.mem_singleton_self _) τ hτ
    have h2 := hYf z τ hτ
    rw [hfdef, map_inv₀, h1, ← zpow_neg] at h2
    have := valuation_unif_zpow_injective z hτ h2
    rw [Finsupp.add_apply]; omega
  obtain ⟨G, hG1, -, -⟩ := JacobianConstruction.ra p K k Ω hp hU C hC E
  have hYfG : Yf ∈ RationallySpannedDivisors C E := principalDivisorsRational_holds p K k Ω hp hU C hC E f Yf hfE hf0 hYf
  have hXUG : X + Yf ∈ RationallySpannedDivisors C E := (hG1 _).1 (add_mem ((hG1 X).2 hXb) ((hG1 Yf).2 hYfG))
  obtain ⟨γD, hγD⟩ := hAv0.1 p K k Ω hp hU C hC E Yf hYfG
  obtain ⟨γXU, hγXU⟩ := hAv0.1 p K k Ω hp hU C hC E (X + Yf) hXUG
  have hb := (hAv0.2.1 p K k Ω hp hU C hC Δ E DU ΛU x h X hDerU hLfU hxE hKpU h.2 hXb).2 Yf γ₁ γD
    γXU hYfG hγ₁ hγD hγXU
  have hc0 := hAv0.2.2.1 p K k Ω hp hU C hC Δ E DU ΛU x h Yf hDerU hLfU hxE hKpU h.2 hYfG f hfE hf0
    hYf γD hγD
  have hoff2 : ∀ V ∈ (X + Yf).support, rp V ≠ rp C.inf := by
    intro V hV heq
    rw [hrpi] at heq
    exact (Finsupp.mem_support_iff.1 hV) (hoff V heq)
  obtain ⟨γ₀, -, -, -, hm, hw, -⟩ := hAR2 p K k Ω hp hU C hC Δ s u rd rp hs hR E DU ΛU x (X + Yf) γXU h
    hinf hDerU hLfU hxE hKpU hku (Or.inr hoff2) hXUG hγXU h.2 hhk
  have hph := hζ.2.2 s u rd rp u' rd' rp' hs hR hR' f Yf 0 hf0 hYf (by
    intro z hz hzs
    have hz' : rp z = C.inf := by
      have := Finsupp.support_single_subset hzs
      simpa using this
    have hz0 := hoff z hz'
    rw [smul_zero, sub_zero] at hz
    exact (Finsupp.mem_support_iff.1 hz) hz0)
  rw [pr_single_eq_rs hp hU hC Δ, hPU] at hph
  have hlin : Δ.av ΛU x X γ₁ h = Δ.av Λ x X γ₁ h - c * Δ.av Λ₀ 0 X γ₁ h := by
    unfold CoordinateDerivation₂.av
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    have e : (ΛU (γ₁ V) - (Finsupp.single C.inf x) V * Δ.dr (γ₁ V)) / γ₁ V * (h : C.F) =
        (Λ (γ₁ V) - (Finsupp.single C.inf x) V * Δ.dr (γ₁ V)) / γ₁ V * (h : C.F) -
          c • ((Λ₀ (γ₁ V) - (Finsupp.single C.inf (0 : C.F)) V * Δ.dr (γ₁ V)) / γ₁ V * (h : C.F)) := by
      simp only [hΛU, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul, sub_zero,
        Algebra.smul_def]
      ring
    rw [e, residue_sub₂ hp hU hC Δ]
    have hl := residue_smul_add hp hU hC Δ V c
      ((Λ₀ (γ₁ V) - (Finsupp.single C.inf (0 : C.F)) V * Δ.dr (γ₁ V)) / γ₁ V * (h : C.F)) 0
    rw [add_zero, residue_zero₂ hp hU hC Δ, add_zero] at hl
    rw [hl]
  rw [← hIsA γ₁ hγ₁] at hlin
  have hkey : Δ.av Λ x X γ₁ h - c * C'.vl P ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) - C'.vl P (ζ U) ∈ s.w := by
    have e : Δ.av Λ x X γ₁ h - c * C'.vl P ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) - C'.vl P (ζ U) =
        Δ.av ΛU x (X + Yf) γXU h + (Δ.rs C.inf (x * (h : C.F) * Δ.dl f) - C'.vl P (ζ U)) := by
      rw [hb, hc0, hlin]; ring
    rw [e]; exact add_mem hw hph
  have hζk : ζ U ∈ C'.FunctionSubfieldOver (k0 K k Ω) := hζ.1 U
  have hsU : (Finsupp.single C'.inf (x' * ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F))) U ∈ C'.FunctionSubfieldOver (k0 K k Ω) := by
    rw [Finsupp.single_apply]; split_ifs
    · exact mul_mem (FL_mono₂ C' bot_le hx') hAk
    · exact zero_mem _
  have hFk : F ∈ C'.FunctionSubfieldOver (k0 K k Ω) := FL_mono₂ C' bot_le hF
  have hvs : C'.vl P ((Finsupp.single C'.inf (x' * ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F))) U) =
      c * C'.vl P ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) := by
    by_cases hU' : C'.inf = U
    · rw [Finsupp.single_apply, if_pos hU', hc, hξU, Finsupp.single_apply, if_pos hU',
        PlaceValueLinearity.value_mul₃ C' hF' P _ _ (hregk _ (FL_mono₂ C' bot_le hx')) (hregk _ hAk)]
    · rw [Finsupp.single_apply, if_neg hU', hc, hξU, Finsupp.single_apply, if_neg hU',
        ← map_zero (algebraMap Ω C'.F), PlaceValueLinearity.value_algebraMap₃, zero_mul]
  rw [Finsupp.add_apply, vl_sub_of_mem C' hF' P _ _ (add_mem (hregk _ hζk) (hregk _ hsU)) (hregk _ hFk),
    PlaceValueLinearity.value_add₂ C' hF' P _ _ (hregk _ hζk) (hregk _ hsU), hvs, hFv]
  have : C'.vl P (ζ U) + c * C'.vl P ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) - Δ.av Λ x X γ₁ h =
      -(Δ.av Λ x X γ₁ h - c * C'.vl P ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) - C'.vl P (ζ U)) := by ring
  rw [this]
  exact neg_mem hkey

end PadicSections.G.Mv
