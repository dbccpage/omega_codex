import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.VanishingStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.RegularLift
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Main02
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.RegularFunctionsConstant

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem regularLiftDerivationValue_of_constantLiftValue (hAvK : DerivationPreservesValuationRing) (hAvZ : ConstantValueAtInfinityVanishes) (hAR : DerivationReductionStep) (hAv0 : LocalEquationProperties)
    (hLeR : LocalEquationAuxiliaryC) (hR2 : R2) (hDe2 : DerivationStatementTwo) : RegularLiftDerivationValue := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁ hbk hbp hbL D δ y γ
    hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ
  haveI : IsAlgClosed Ω := hU.2.2.1
  set E₂ := C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b} with hE₂
  have hE₂k : E₂ ≤ C'.ptF (k0 K k Ω) P := by
    refine sup_le (ptF_mono C' P hL₁) ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin K _ (Or.inl hbk)
  have hinf : Infinite (E₂ ⊓ k0 K k Ω : IntermediateField K Ω) := by
    haveI := infinite_of_isSepClosed hK
    refine Infinite.of_injective (fun c : K => (⟨algebraMap K Ω c,
      ⟨E₂.algebraMap_mem c, (k0 K k Ω).algebraMap_mem c⟩⟩ : (E₂ ⊓ k0 K k Ω : IntermediateField K Ω))) ?_
    intro c d hcd
    exact (algebraMap K Ω).injective (congrArg Subtype.val hcd)
  have key : ∀ h ∈ Δ.FormsWithBoundedPoles 0, h ∈ C.FunctionSubfieldOver ⊥ → Δ.av δ 0 (X + y) γ h = 0 := by
    intro h hh hhb
    have hhE : h ∈ C.FunctionSubfieldOver E₂ := FL_mono₂ C bot_le hhb
    have hhk : h ∈ C.FunctionSubfieldOver (k0 K k Ω) := FL_mono₂ C bot_le hhb
    have haE : Δ.av δ 0 (X + y) γ h ∈ E₂ :=
      hAv0.2.2.2 p K k Ω hp hU C hC Δ E₂ D δ 0 h (X + y) hDer hLf (Subfield.zero_mem _) hKp hh hXyG
        hhE γ hγ
    set a := Δ.av δ 0 (X + y) γ h with ha
    have haK : a ∈ C'.ptF (k0 K k Ω) P := hE₂k haE
    have hreg : ∀ U : C'.CurvePlace₂, ∃ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ U.1 ∧ C'.vl P f = a := by
      intro U
      refine (hAR p K k Ω hp hU).2 C' hC' P U hP a haK ?_
      intro s u' rd' rp' hs hR' _
      obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC s hs
      have hku : ∀ f ∈ C.FunctionSubfieldOver E₂, f ∈ u → δ f ∈ u :=
        derivationLiftPreservesFunctions_of_hypothesis placeDivisorFirstStatement_holds p K k Ω hp hU C hC s u rd rp hs hR E₂ ⊥ D δ bot_le bot_le hDer
          (hAvK p K k Ω hp hU C' hC' P hP L₁ b hL₁ hbk hbp hbL D hDer hD0 hD1 s u' rd' rp' hs hR')
          hLf (fun f hf => by
            rw [hδ0 f (FL_mono₂ C bot_le hf)]; exact Subfield.zero_mem _)
      exact regularLiftValueIntegral_of hAv0.2.1 hLeR hR2 p K k Ω hp hU C hC Δ s u rd rp hs hR E₂ D δ (X + y) γ h
        hinf hDer hLf hKp hku hXyG hγ hh hhk
    obtain ⟨f₀, hf₀k, -, hf₀⟩ := hreg C'.inf
    have huniq := (((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).2.1 hP a haK).1
    have hall : ∀ U : C'.CurvePlace₂, f₀ ∈ U.1 := by
      intro U
      obtain ⟨f, hfk, hfU, hf⟩ := hreg U
      have : f = f₀ := huniq.unique ⟨hfk, hf⟩ ⟨hf₀k, hf₀⟩
      rw [← this]; exact hfU
    obtain ⟨c, hc⟩ := PadicSections.V.regularEverywhereConstant_holds Ω C'.F hC'.1 f₀ hall
    have hac : a = c := by rw [← hf₀, ← hc, PlaceValueLinearity.value_algebraMap₃]
    have hck : c ∈ k0 K k Ω := by
      by_contra hcn
      exact algebraMap_not_mem_functionsOver_of_not_mem hp hU hC' (k0 K k Ω) hcn (hc ▸ hf₀k)
    exact hAvZ p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁ hbk hbp hbL D δ y γ
      hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ h hh hhb (by rw [← ha, hac]; exact hck)
  have hG : Δ.K₀ ∈ RationallySpannedDivisors C ⊥ := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 ⊥).1
  simp only [RationallySpannedDivisors, Set.mem_ofPred_eq] at hG
  have hO := hG 0
  simp only [Cv.IsSpannedOverSubfield, Cv.nInf, zero_smul, add_zero] at hO
  have hspan : (Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) =
      Submodule.span Ω (((Δ.FormsWithBoundedPoles 0 : Submodule Ω C.F) : Set C.F) ∩ C.FunctionSubfieldOver ⊥) := by
    simpa only [CoordinateDerivation₂.FormsWithBoundedPoles, add_zero] using hO
  intro h hh
  rw [hspan] at hh
  induction hh using Submodule.span_induction with
  | mem g hg => exact key g hg.1 hg.2
  | zero => exact av_zero_right hp hU hC Δ δ 0 (X + y) γ
  | add a c _ _ iha ihc =>
    have e := av_smul_add hp hU hC Δ δ 0 (X + y) γ 1 a c
    rw [one_smul, one_mul] at e
    rw [e, iha, ihc, add_zero]
  | smul r a _ iha =>
    have e := av_smul_add hp hU hC Δ δ 0 (X + y) γ r a 0
    rw [add_zero, av_zero_right hp hU hC Δ, add_zero] at e
    rw [e, iha, mul_zero]

end PadicSections.G.Mv
