import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.ConstantFieldPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.NonvanishingTranslates
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.PointOffZerosStatement

noncomputable section

open Classical

namespace PadicSections.G.SectionNonvanishingTranslate

open PadicSections.G.ThetaVarieties

theorem sectionNonzeroAtFixedTranslate_of (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hDv : Dv) (hS3 : S3)
    (hSx0 : PlaceDivisorThirteenthStatement) : SectionNonzeroAtFixedTranslate := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL n A f hn hA hf hf0 F
  have hC0 := c0_of p K k Ω hp hU
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hC0.1
  have hk0L : k0 K k Ω ≤ L := (hC0.2.1 L hL).1
  obtain ⟨L2, hL2, hle, hF2⟩ := ThetaSectionTranslateProduct.exists_closed_extension_forall_isRationalPoint hp hU T hT L hL F
  have hf2 := (hS0b p K k Ω hp hU h T hT L hL n A f hn hA hf).2.1 L2 hL2 hle
  have hA2 : T.IsFixedOverSubfield L2 A := fun σ hσ => hA σ (fun c hc => hσ c (hle hc))
  obtain ⟨N, A2, hN, hA2', hΦ⟩ := ThetaSectionTranslateProduct.exists_prod_translates_mem_sections hS0a hS0c hp hU T hT L2 hL2 hn hA2 hf2 F hF2
  obtain ⟨Z, hZ⟩ := ThetaSectionTranslateProduct.exists_prod_translates_ne_zero hS0b hS0c hp hU T hT L2 hL2 hn hA2 hf2 hf0 F hF2
  have hp2 := hp.two_le
  have hm2 : 2 ≤ p * N + 1 := by nlinarith
  have hpm : ¬ p ∣ p * N + 1 := by
    intro hd
    have := (Nat.dvd_add_right (dvd_mul_right p N)).1 hd
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hmN : N + 2 ≤ (p * N + 1) ^ 2 := by nlinarith
  have aS2 := hS0a p K k Ω hp hU h T hT L2 hL2
  have hnegA : T.IsFixedOverSubfield L2 (-A2) := fun σ hσ => by rw [smul_neg, hA2' σ hσ]
  obtain ⟨B, hB, hBs, hBn⟩ := aS2.2.2.2 ((p * N + 1) ^ 2 - N) (-A2) {Z} (by omega) hnegA
  have hD := aS2.1 _ B (by omega) hB
  rw [hBs] at hD
  have hΨ := aS2.2.1 N _ A2 (-A2) _ _ hN (by omega) hA2' hnegA hΦ hD
  have eN : N + ((p * N + 1) ^ 2 - N) = (p * N + 1) ^ 2 := by omega
  have eA : A2 + -A2 = (p * N + 1) • (0 : T.M) := by rw [smul_zero, add_neg_cancel]
  rw [eN, eA] at hΨ
  have hΨZ : ((fun Z => f Z * ∏ X ∈ F, f (Z + X)) * T.ThetaTranslateProduct B) Z ≠ 0 :=
    mul_ne_zero hZ (hBn Z (by simp))
  obtain ⟨Y, hY, hΨY⟩ := SectionNonvanishingBasePoint.exists_base_fixed_point_section_ne_zero hS0a hS0b hS0d hDv hS3 hSx0 hp hU T hT L2 hL2
    hm2 hpm hΨ hΨZ
  refine ⟨Y, fun σ hσ => hY σ (fun c hc => hσ c (hk0L hc)), fun X hX hXY => hΨY ?_⟩
  simp only [Pi.mul_apply]
  rw [Finset.prod_eq_zero hX (by rw [add_comm]; exact hXY)]
  simp

end PadicSections.G.SectionNonvanishingTranslate
