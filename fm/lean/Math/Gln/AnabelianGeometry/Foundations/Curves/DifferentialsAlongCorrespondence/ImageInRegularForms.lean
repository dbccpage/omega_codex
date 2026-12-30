import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.UniformizerDerivative

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem admissibleValuesAreFormValues_of_parts (hKa0 : KodairaSpencerStatement) (hDe2 : DerivationStatementTwo) (hRg : LiftedDerivationRegular) (hUn : ExistsRationalUniformizerUpToConstant) (hKU : DerivationLiftPreservesFunctions)
    (hAR : DerivationReductionStep) : AdmissibleValuesAreFormValues := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X hX D δ γ had h hh hk f hf hfv
  have : IsAlgClosed Ω := hU.2.2.1
  have hF' := hC'.1
  have hreg := LiftedDerivationValues.reg hp hU hC' hP
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun c hc =>
    IntermediateField.subset_adjoin _ _ (Or.inl hc)
  have hdr' : ∀ q ∈ C'.FunctionSubfieldOver (k0 K k Ω), Δ'.dr q ∈ C'.FunctionSubfieldOver (k0 K k Ω) :=
    ((hDe2 p K k Ω hp hU C' hC' Δ').2.2.2 (k0 K k Ω)).2
  have hDer := LiftedDerivationValues.derOn_pointField_of_fl hp hU hDe2 hC' Δ' hP had.1
  have hKp := hRg p K k Ω hp hU C hC Δ _ D δ hE hDer had.2.1 had.2.2.1
  have hkill := DerivationKillsBaseField.kill hp hU hC Δ hE hDer had.2.1 had.2.2.1
  have hJ8 := relativePlaceSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds genericValuesStatement_holds
  have hCl := UniformizerDerivationRegular.cl_k0 hU
  unfold CoordinateDerivation₂.FormsWithBoundedPoles
  refine Submodule.subset_span ?_
  intro U t' ht'
  obtain ⟨τ, hτ, b, hu⟩ := hUn p K k Ω hp hU C' hC' U
  have hdπ : Δ'.dr (τ - algebraMap Ω C'.F b) = Δ'.dr τ := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hK' := Δ'.hK U _ hu
  rw [hdπ] at hK'
  have hvt : U.1.valuation t' = U.1.valuation (τ - algebraMap Ω C'.F b) :=
    le_antisymm (hu.2 _ ht'.1) (ht'.2 _ hu.1)
  have hd0 : Δ'.dr τ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hK'
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero U hu) hK'.symm
  set g := f / Δ'.dr τ with hgdef
  have hg : g ∈ C'.FunctionSubfieldOver (k0 K k Ω) := div_mem hf (hdr' τ hτ)
  have hfg : f = g * Δ'.dr τ := by rw [hgdef, div_mul_cancel₀ _ hd0]
  have hgU : g ∈ U.1 := by
    have hall : ∀ (s : Sp Ω) (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F)
        (rp' : C'.CurvePlace₂ → C'.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' → rp' P = U →
        C'.vl P g ∈ s.w := by
      intro s u' rd' rp' hs hRj hrp
      set c := C'.vl P (Δ'.dr τ) with hcdef
      have hcE : c ∈ C'.ptF (k0 K k Ω) P := LiftedDerivationValues.val_mem hp hU hC' hP (hdr' τ hτ)
      have hc0 : c ≠ 0 := by
        intro h0
        apply hd0
        refine FormValueLinearity.inj hp hU hC' hP (hdr' τ hτ) (zero_mem _) ?_
        have hv0 : C'.vl P 0 = 0 := by
          have := PlaceValueLinearity.value_algebraMap₃ C' P 0
          rwa [map_zero] at this
        rw [← hcdef, h0, hv0]
      have hvg : C'.vl P g = c⁻¹ * Δ.av δ 0 X γ h := by
        have e := PlaceValueLinearity.value_mul₃ C' hF' P g (Δ'.dr τ) (hreg g hg) (hreg _ (hdr' τ hτ))
        rw [← hfg, hfv, ← hcdef] at e
        rw [e]
        field_simp
      rw [hvg]
      obtain ⟨u, rd, rp, hRjC⟩ := jR_holds p K k Ω hp hU C hC s hs
      let DU : Ω → Ω := fun z => c⁻¹ * D z
      let δU : C.F → C.F := fun q => algebraMap Ω C.F c⁻¹ * δ q
      have hcinvE : c⁻¹ ∈ C'.ptF (k0 K k Ω) P := inv_mem hcE
      have hDU : DerOn (C'.ptF (k0 K k Ω) P).toSubfield DU := by
        intro a ha b' hb
        obtain ⟨h1, h2, h3⟩ := hDer a ha b' hb
        refine ⟨mul_mem hcinvE h1, ?_, ?_⟩
        · simp only [DU]; rw [h2]; ring
        · simp only [DU]; rw [h3]; ring
      have hLU : IsDerivationLiftToFunctions C (C'.ptF (k0 K k Ω) P) DU δU := by
        refine ⟨fun a ha b' hb => ?_, fun a ha => ?_⟩
        · obtain ⟨h1, h2, h3⟩ := had.2.1.1 a ha b' hb
          refine ⟨mul_mem (FormValueLinearity.alg_mem hcinvE) h1, ?_, ?_⟩
          · simp only [δU]; rw [h2]; ring
          · simp only [δU]; rw [h3]; ring
        · simp only [δU, DU]; rw [had.2.1.2 a ha, map_mul]
      have hKpU : Δ.IsPolarPartOfDerivation (C'.ptF (k0 K k Ω) P) δU (Finsupp.single C.inf 0) := by
        intro V q hq hqV
        have h1 := hKp V q hq hqV
        simp only [Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul, sub_zero] at h1 ⊢
        exact V.1.mul_mem _ _ (V.2.1 _) h1
      have hO : ∀ a ∈ C'.ptF (k0 K k Ω) P, a ∈ s.w → DU a ∈ s.w := by
        intro a ha haw
        obtain ⟨q, hq, rfl⟩ := LiftedDerivationValues.pre hp hU hC' hP ha
        have hj := (hJ8 p K k Ω hp hU C' hC' s u' rd' rp' hs hRj).2.2 (k0 K k Ω) hCl hs
        have hqU : q ∈ U.1 := by
          rw [← hrp]; exact ((hj q hq P).1).mpr ⟨hreg q hq, haw⟩
        have hdq := UniformizerDerivationRegular.deriv_div_deriv_uniformizer_mem_of_regular hKa0 hDe2 hp hU hC' Δ' hτ hu hd0 q hq hqU
        have hdqk : Δ'.dr q / Δ'.dr τ ∈ C'.FunctionSubfieldOver (k0 K k Ω) := div_mem (hdr' q hq) (hdr' τ hτ)
        have hw := (((hj _ hdqk P).1).mp (by rw [hrp]; exact hdq)).2
        have e := PlaceValueLinearity.value_mul₃ C' hF' P (Δ'.dr q / Δ'.dr τ) (Δ'.dr τ) (hreg _ hdqk)
          (hreg _ (hdr' τ hτ))
        rw [div_mul_cancel₀ _ hd0, ← hcdef] at e
        simp only [DU]
        rw [had.1 q hq, e]
        have e2 : c⁻¹ * (C'.vl P (Δ'.dr q / Δ'.dr τ) * c) = C'.vl P (Δ'.dr q / Δ'.dr τ) := by
          field_simp
        rw [e2]
        exact hw
      have hku := hKU p K k Ω hp hU C hC s u rd rp hs hRjC (C'.ptF (k0 K k Ω) P) (k0 K k Ω) DU δU
        le_rfl hE hDU hO hLU (fun q hq => by
          simp only [δU]; rw [hkill q hq, mul_zero]; exact zero_mem _)
      have har := (hAR p K k Ω hp hU).1 C hC Δ s u rd rp hs hRjC (C'.ptF (k0 K k Ω) P) DU δU X γ h
        hE hDU hLU hKpU hku hX.1 had.2.2.2 hh hk
      rw [UniformizerDerivationRegular.av_const_mul hp hU hC Δ δ X γ h c⁻¹] at har
      exact har
    obtain ⟨g', hg', hg'U, hvl⟩ := (hAR p K k Ω hp hU).2 C' hC' P U hP (C'.vl P g)
      (LiftedDerivationValues.val_mem hp hU hC' hP hg) hall
    rw [← FormValueLinearity.inj hp hU hC' hP hg' hg hvl]; exact hg'U
  rw [hfg, map_mul]
  have hle : U.1.valuation g ≤ 1 := (U.1.valuation_le_one_iff _).mpr hgU
  calc U.1.valuation g * U.1.valuation (Δ'.dr τ) ≤ 1 * U.1.valuation (Δ'.dr τ) :=
        by gcongr
    _ = U.1.valuation t' ^ (-((Δ'.K₀ + 0) U)) := by rw [one_mul, hK', hvt, add_zero]

end PadicSections.G.Mv
