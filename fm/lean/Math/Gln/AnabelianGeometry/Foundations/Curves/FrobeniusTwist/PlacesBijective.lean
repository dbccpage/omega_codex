import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PropertyStatements

noncomputable section

open Classical Polynomial

namespace PadicSections.G.PlaceBijectionUnderPowers

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.UnderlyingPlaceValue PadicSections.G.TwistPowerIsomorphism PadicSections.G.PlaceComapUniformizer PadicSections.G.ValuationComapComparison₂

theorem mem_pow_iff {F : Type} [Field F] (W : ValuationSubring F) (y : F) {n : ℕ} (hn : n ≠ 0) :
    y ^ n ∈ W ↔ y ∈ W := by
  refine ⟨fun h => ?_, fun h => W.pow_mem h n⟩
  have hint : IsIntegral W y := ⟨X ^ n - C ⟨y ^ n, h⟩, monic_X_pow_sub_C _ hn, by simp⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hw]; exact w.2

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p i : ℕ} {C C₁ : Cv k Ω}
  {J : C.F →ₐ[Ω] C₁.F} [Fact p.Prime] [CharP C₁.F p]

theorem placeBelow_eq_plc (hΩ : IsAlgClosed Ω) (hT : IsFrobeniusTwistMap k p i C C₁ J) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel)
    (W : C₁.CurvePlace₂) : und J W = frobeniusTwistPlaceBelow hΩ hT W := by
  apply Subtype.ext
  rw [placeBelow_val_eq_comap PadicSections.G.UnderlyingPlaceExists.placeBelow_statement_holds hC hC₁, plc_val_eq_comap]
  ext x
  simp only [ValuationSubring.mem_comap]
  show J x ∈ W.1 ↔ (Φ hT).symm x ∈ W.1
  have h1 : J x = ((Φ hT).symm x) ^ p ^ i := by rw [← Φ_spec hT, RingEquiv.apply_symm_apply]
  rw [h1]
  exact mem_pow_iff W.1 _ (pow_ne_zero i (Fact.out : p.Prime).ne_zero)

theorem plc_bijective (hΩ : IsAlgClosed Ω) (hT : IsFrobeniusTwistMap k p i C C₁ J) :
    Function.Bijective (frobeniusTwistPlaceBelow hΩ hT) := by
  refine ⟨fun W W' h => Subtype.ext ?_, fun V => ?_⟩
  · have h1 := congrArg Subtype.val h
    rw [plc_val_eq_comap, plc_val_eq_comap] at h1
    ext y
    have h2 := congrArg (fun A : ValuationSubring C.F => Φ hT y ∈ A) h1
    simpa using h2
  · refine ⟨⟨V.1.comap (Φ hT).toRingHom, fun a => ?_, fun htop => V.2.2 (eq_top_iff.2 fun x _ => ?_)⟩,
      Subtype.ext ?_⟩
    · rw [ValuationSubring.mem_comap]
      show Φ hT (algebraMap Ω C₁.F a) ∈ V.1
      rw [Φ_alg]; exact V.2.1 _
    · have h1 : (Φ hT).symm x ∈ V.1.comap (Φ hT).toRingHom := by
        rw [htop]; exact ValuationSubring.mem_top _
      simpa using h1
    · change (V.1.comap (Φ hT).toRingHom).comap (Φ hT).symm.toRingHom = V.1
      ext x
      simp

end PadicSections.G.PlaceBijectionUnderPowers
