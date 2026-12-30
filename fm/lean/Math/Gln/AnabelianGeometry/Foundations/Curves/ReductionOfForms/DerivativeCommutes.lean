import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfForms.WellDefined
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfForms.InducedDerivation
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Z

open PadicSections.Z

open PadicSections.B PadicSections.V

theorem derivationCommutesWithReduction_of_bounded_derivation (h1 : RFwdCut_BddDerG) : DerivationCommutesWithReduction := by
  intro E _ O F _ _ Fb _ _ hc G hG t ht hdt
  haveI : IsAlgClosed E := hc.1
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := hc.2.2.2.1
  obtain ⟨de, hdeA, a0, ha0, hv0⟩ := h1 E O F Fb hc.1 G hG
  obtain ⟨deb, hdeb⟩ := derivation_induces_derivation_on_reduction E O F Fb G de hdeA
  have hrk := finrank_kaehler_funField_eq_one_univ (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  have hsp := (finrank_eq_one_iff_of_nonzero' _ hdt).mp hrk
  have hφ : ∀ a ∈ G.A, deb.liftKaehlerDifferential
      (KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red a)) = G.red (de a) := by
    intro a ha
    rw [Derivation.liftKaehlerDifferential_comp_D, hdeb a ha]
  obtain ⟨c0, hc0⟩ := hsp (KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red a0))
  have h0 : G.red (de a0) = c0 * G.red (de t) := by
    rw [← hφ a0 ha0, ← hc0, LinearMap.map_smul, hφ t ht, smul_eq_mul]
  have hr0 : G.red (de a0) ≠ 0 := by
    intro h
    rw [RFwdBase_red_eq_zero G (hdeA _ ha0), hv0] at h
    exact lt_irrefl _ h
  have hrt : G.red (de t) ≠ 0 := fun h => hr0 (by rw [h0, h, mul_zero])
  have hvt := RFwdBase_val_one G (hdeA t ht) hrt
  obtain ⟨hinv, hinvr⟩ := RFwdBase_inv G (hdeA t ht) hvt
  have hdt0 : de t ≠ 0 := fun h => hrt (by rw [h, goodRed_red_zero])
  refine ⟨(de t)⁻¹ • de, ?_, ?_, ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hdt0]
  · intro a ha
    rw [Derivation.smul_apply, smul_eq_mul]
    exact G.A.mul_mem _ _ hinv (hdeA a ha)
  · intro a ha
    obtain ⟨c, hc'⟩ := hsp (KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red a))
    have hca : G.red (de a) = c * G.red (de t) := by
      rw [← hφ a ha, ← hc', LinearMap.map_smul, hφ t ht, smul_eq_mul]
    rw [← hc', Derivation.smul_apply, smul_eq_mul, RFwdBase_red_mul G hinv (hdeA a ha), hca,
      ← mul_assoc, mul_comm (G.red (de t)⁻¹) c, mul_assoc, hinvr, mul_one]

theorem separatingDerivation_of_bounded_derivation (h1 : RFwdCut_BddDerG) : SeparatingDerivationReduction := by
  intro E _ O F _ _ Fb _ _ hc _ G hG t ht hdt
  obtain ⟨D, hD1, hDA, hDr⟩ := derivationCommutesWithReduction_of_bounded_derivation h1 E O F Fb hc G hG t ht hdt
  haveI : IsAlgClosed E := hc.1
  have hrk := finrank_kaehler_funField_eq_one_univ E F G.fun_F
  have hdt0 : KaehlerDifferential.D E F t ≠ 0 := by
    intro h
    have := congrArg D.liftKaehlerDifferential h
    rw [Derivation.liftKaehlerDifferential_comp_D, hD1, map_zero] at this
    exact one_ne_zero this
  refine ⟨hdt0, fun f hf => ⟨D f, hDA f hf, ?_, hDr f hf⟩⟩
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' _ hdt0).mp hrk (KaehlerDifferential.D E F f)
  have hDf : D f = c := by
    have := congrArg D.liftKaehlerDifferential hc'
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hD1, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [hDf, hc']

end Z
end G
end PadicSections
