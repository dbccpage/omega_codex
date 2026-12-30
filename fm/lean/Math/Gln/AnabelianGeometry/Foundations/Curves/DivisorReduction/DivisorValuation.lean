import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.SimpleZero
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.DivisorPushforward
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.InvariantDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]

theorem mem_riemannRochSpace_iff_neg_le_div (hF : B.IsFunField Ω F) {f : F} {Df : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F f Df) (X : B.HDiv Ω F) : f ∈ B.LSp X ↔ ∀ V, -X V ≤ Df V := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
  exact PadicSections.G.ResidueValueDivisor.inL_iff_neg_le_of_isDivOf (PadicSections.V.CBaseT_base Ω F hF).2.1 hD X

theorem deg_principal_divisor_eq_zero (hF : B.IsFunField Ω F) {f : F} (hf : f ≠ 0) {Df : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F f Df) : B.HDiv.deg Df = 0 :=
  PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions Ω F hF Df ⟨f, hf, hD⟩

theorem exists_eq_algebraMap_of_mem_riemannRochSpace_zero (hF : B.IsFunField Ω F) {f : F} (hf : f ∈ B.LSp (0 : B.HDiv Ω F)) :
    ∃ c : Ω, f = algebraMap Ω F c := by
  have h1 : (1 : F) ∈ B.LSp (0 : B.HDiv Ω F) := by
    rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
    intro V t ht
    simp
  have hr := (PadicSections.V.CBaseT_base Ω F hF).2.2.2.1
  have hne : (⟨1, h1⟩ : B.LSp (0 : B.HDiv Ω F)) ≠ 0 := by
    intro h; exact one_ne_zero (congr_arg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hr ⟨f, hf⟩
  refine ⟨c, ?_⟩
  have := congr_arg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.algebraMap_eq_smul_one]

theorem one_lt_valuation_of_isDivOf_neg (hF : B.IsFunField Ω F) {f : F} {Df : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F f Df) (V : B.HPlace Ω F) (h : Df V < 0) : 1 < V.1.valuation f := by
  have := (mem_place_iff_nonneg_of_isDivOf₂ hF hD V).not.2 (by omega)
  rw [← ValuationSubring.valuation_le_one_iff, not_le] at this
  exact this

theorem div_apply_eq_of_valuation_eq (hF : B.IsFunField Ω F) {f f' : F} {Df Df' : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F f Df) (hD' : B.IsDivOf Ω F f' Df') (V : B.HPlace Ω F)
    (h : V.1.valuation f = V.1.valuation f') : Df V = Df' V := by
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  rw [hD V t ht, hD' V t ht] at h
  exact zpow_right_injective₀ h0 (ne_of_lt ht.1) h

end PadicSections.G.ThetaVarieties
