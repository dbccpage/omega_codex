import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.SignSymmetry
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace NegInverseShift

theorem negInv {Ω : Type} [Field Ω] (n : ℤ) : ((-1 : Ω) ^ n)⁻¹ = (-1 : Ω) ^ n := by
  rw [← inv_zpow, inv_neg, inv_one]

theorem shift (hJh : PlaceDivisorSeventhStatement) (hUq : PlaceDivisorEighthStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {Φ : C.Frm} {d : C.Dv → Ω} (hd : Cv.IsThetaDeterminant Φ d) {f : C.F} {Df : C.Dv}
    (hf : f ≠ 0) (hD : B.IsDivOf Ω C.F f Df) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 →
      d (D - Df) = a * (∏ V ∈ D.support, C.lead Φ V Df f ^ D V)⁻¹ *
        (-1 : Ω) ^ FrameSignBilinear.βZ Φ Df D * d D := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  obtain ⟨-, hz, hR⟩ := hJh p K k Ω hp hU C hC Φ d hd
  have hdeg : Df.deg = 0 := LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ inferInstance hC hf hD
  have hl : ∀ V, C.lead Φ V Df f ≠ 0 := fun V => LeadingCoefficientPrincipal.lead_ne hc Φ V hf hD
  let P : C.Dv → Ω := fun D => ∏ V ∈ D.support, C.lead Φ V Df f ^ D V
  let q : C.Dv → Ω := fun D => P D * (-1 : Ω) ^ FrameSignBilinear.βZ Φ Df D
  let d' : C.Dv → Ω := fun D => d (D - Df) * q D
  have hP : ∀ (Z : C.Dv) (V : C.CurvePlace₂), P Z = P (Z - C.pnt V) * C.lead Φ V Df f := by
    intro Z V
    have h1 := Finsupp.prod_add_index' (f := Z - C.pnt V) (g := C.pnt V)
      (h := fun W n => C.lead Φ W Df f ^ n) (fun W => zpow_zero _)
      (fun W a b => zpow_add₀ (hl W) a b)
    rw [sub_add_cancel] at h1
    have h2 : (C.pnt V).prod (fun W n => C.lead Φ W Df f ^ n) = C.lead Φ V Df f := by
      show (Finsupp.single V (1 : ℤ)).prod _ = _
      rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
    show Z.prod _ = (Z - C.pnt V).prod _ * _
    rw [h1, h2]
  have hPne : ∀ D, P D ≠ 0 := fun D =>
    Finset.prod_ne_zero_iff.2 fun V _ => zpow_ne_zero _ (hl V)
  have hm1 : ∀ n : ℤ, (-1 : Ω) ^ n ≠ 0 := fun n => zpow_ne_zero _ (by norm_num)
  have hR' : ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, Cv.IsLeadingCoeffRepresentative Φ d' Z h := by
    intro Z hZ
    have hZ' : (Z - Df).deg = (C.g : ℤ) := by
      have := (B.degHom Ω C.F).map_sub Z Df
      change (Z - Df).deg = Z.deg - Df.deg at this
      rw [this, hZ, hdeg, sub_zero]
    obtain ⟨h₁, hmem, hV⟩ := hR (Z - Df) hZ'
    have hL := RiemannRochSpaceTranslate.riemannRochSpace_add_principal (D := Z - Df) hf hD
    rw [sub_add_cancel] at hL
    have hmem'' : f⁻¹ * h₁ ∈ B.LSp Z := by
      rw [hL]; exact Submodule.mem_map.2 ⟨h₁, hmem, rfl⟩
    refine ⟨q Z • (f⁻¹ * h₁), Submodule.smul_mem _ _ hmem'', fun V => ?_⟩
    have hin := (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hmem'') V (Φ.t V) (Φ.ht V)
    have hsm : ∀ (b : Ω) (x : C.F), C.cf V (Φ.t V) (Z V) (b • x) = b * C.cf V (Φ.t V) (Z V) x := by
      intro b x
      have h0 := (hc V _ (Φ.ht V)).2.1 (Z V) (-1) 0 0
      have h1 := (hc V _ (Φ.ht V)).2.1 (Z V) b x 0
      simp only [smul_zero, add_zero, neg_mul, one_mul, neg_add_cancel] at h0
      rw [add_zero, h0, add_zero] at h1
      exact h1
    have e1 : Z - C.pnt V - Df = (Z - Df) - C.pnt V := by abel
    have e2 : h₁ = f * (f⁻¹ * h₁) := by rw [mul_inv_cancel_left₀ hf]
    have e3 := LeadingCoefficientPrincipal.lead_mul hc Φ V hD hin
    have e4 : FrameSignBilinear.βZ Φ Df Z = FrameSignBilinear.βZ Φ Df (Z - C.pnt V) + FrameSignBilinear.sZ Φ Df V := by
      have := FrameSignBilinear.signExponentForm_add_right Φ Df (Z - C.pnt V) (C.pnt V)
      rw [sub_add_cancel] at this
      rw [this]
      show _ + FrameSignBilinear.βZ Φ Df (Finsupp.single V 1) = _
      rw [FrameSignBilinear.βZ_single]
    show d (Z - C.pnt V - Df) * q (Z - C.pnt V) = _
    have e3' : C.cf V (Φ.t V) ((Z - Df) V) h₁ = C.lead Φ V Df f * C.cf V (Φ.t V) (Z V) (f⁻¹ * h₁) := by
      conv_lhs => rw [e2]
      exact e3
    rw [hsm, e1, hV V, e3']
    simp only [q]
    rw [hP Z V, e4, FrameSignBilinear.frameSign_eq_neg_one_zpow, FrameSignBilinear.frameSign_eq_neg_one_zpow, FrameSignBilinear.sZ_sub, zpow_sub₀ (by norm_num),
      zpow_add₀ (by norm_num), div_eq_mul_inv, negInv]
    ring
  have hU' := hUq p K k Ω hp hU C hC Φ d hd d' hR'
  have hD0 : (Φ.D₀ - Df).deg = (C.g : ℤ) - 1 := by
    have := (B.degHom Ω C.F).map_sub Φ.D₀ Df
    change (Φ.D₀ - Df).deg = Φ.D₀.deg - Df.deg at this
    rw [this, Φ.hdeg, hdeg, sub_zero]
  have hdne : d (Φ.D₀ - Df) ≠ 0 := fun h =>
    (hz _ hD0).1 h (by rw [LeadingCoefficientPrincipal.ell_sub hf hD]; exact Φ.hℓ)
  refine ⟨d' Φ.D₀, mul_ne_zero hdne (mul_ne_zero (hPne _) (hm1 _)), fun D hD => ?_⟩
  have h2 := hU' D hD
  simp only [d', q] at h2
  have hPD := hPne D
  have hmD := hm1 (FrameSignBilinear.βZ Φ Df D)
  have hsq : (-1 : Ω) ^ FrameSignBilinear.βZ Φ Df D * (-1 : Ω) ^ FrameSignBilinear.βZ Φ Df D = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  have hone : (P D * (-1 : Ω) ^ FrameSignBilinear.βZ Φ Df D) * ((P D)⁻¹ * (-1 : Ω) ^ FrameSignBilinear.βZ Φ Df D) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hPD, hsq, one_mul]
  have key : d (D - Df) = d (D - Df) * (P D * (-1 : Ω) ^ FrameSignBilinear.βZ Φ Df D) *
      ((P D)⁻¹ * (-1 : Ω) ^ FrameSignBilinear.βZ Φ Df D) := by
    rw [mul_assoc, hone, mul_one]
  rw [key, h2]
  simp only [d', q, P]
  ring

end NegInverseShift
end PadicSections.G.ThetaVarieties
