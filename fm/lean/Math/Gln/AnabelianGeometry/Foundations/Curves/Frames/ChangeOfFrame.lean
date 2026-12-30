import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Frames.ChangeOfUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.Frames.Signs
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem qd_const_mul_inv {M Ω : Type} [AddCommGroup M] [Field Ω] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (c : Ωˣ) :
    IsQuadraticUnitsFunction (fun x => c * (Q x)⁻¹) := by
  have key : ∀ p q r s : Ωˣ, (c * p⁻¹) * (c * q⁻¹) * (c * r⁻¹) * (c * s⁻¹) = c ^ 4 * (p * q * r * s)⁻¹ := by
    intro p q r s
    simp only [mul_inv, pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  intro x a b e
  simp only
  rw [key, key, hQ x a b e]

theorem curveWithFormFirstStatement_of (hJh : PlaceDivisorSeventhStatement) (hQb : Qb) (hUq : PlaceDivisorEighthStatement) : CurveWithFormFirstStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ Φ' d d' hd hd'
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  obtain ⟨-, hz', hR'⟩ := hJh p K k Ω hp hU C hC Φ' d' hd'
  let w : C.CurvePlace₂ → Ωˣ := fun V => Units.mk0 (C.cf V (Φ.t V) 0 (Φ'.t V / Φ.t V))
    (UnitConstantCoefficient.ne0 hc (Φ.ht V) (UniformizerChange.unif_ratio (Φ.ht V) (Φ'.ht V)))
  obtain ⟨Q, hQd, hQ⟩ := hQb C.CurvePlace₂ Ω (FrameChangeBilinear.bu Φ Φ' w) (FrameChangeBilinear.bu_comm Φ Φ' w)
  let d'' : C.Dv → Ω := fun D => d' D * (Q D : Ω)
  have hR'' : ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, Cv.IsLeadingCoeffRepresentative Φ d'' Z h := by
    intro Z hZ
    obtain ⟨h, hmem, hV⟩ := hR' Z hZ
    refine ⟨(Q Z : Ω) • h, Submodule.smul_mem _ _ hmem, fun V => ?_⟩
    have hin := (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hmem) V (Φ.t V) (Φ.ht V)
    have hq' := congrArg Units.val (hQ Z V)
    rw [Units.val_mul, FrameChangeBilinear.coe_prod_bu_zpow] at hq'
    have hsm : C.cf V (Φ.t V) (Z V) ((Q Z : Ω) • h) = (Q Z : Ω) * C.cf V (Φ.t V) (Z V) h := by
      have h0 := (hc V _ (Φ.ht V)).2.1 (Z V) (-1) 0 0
      have h1 := (hc V _ (Φ.ht V)).2.1 (Z V) (Q Z : Ω) h 0
      simp only [smul_zero, add_zero, neg_mul, one_mul, neg_add_cancel] at h0
      rw [add_zero, h0, add_zero] at h1
      exact h1
    have e : C.pnt V = Finsupp.single V 1 := rfl
    show d' (Z - C.pnt V) * (Q (Z - C.pnt V) : Ω) = _
    rw [hsm, hV V, UniformizerChange.change hc (Φ.ht V) (Φ'.ht V) hin, FrameChangeBilinear.sg_change_of_frame Φ Φ' Z V, e,
      ← hq']
    simp only [w, Units.val_mk0]
    ring
  have hUq' := hUq p K k Ω hp hU C hC Φ d hd d'' hR''
  have hne : d' Φ.D₀ ≠ 0 := fun h => (hz' Φ.D₀ Φ.hdeg).1 h Φ.hℓ
  refine ⟨fun D => (Units.mk0 (d' Φ.D₀) hne * Q Φ.D₀) * (Q D)⁻¹, qd_const_mul_inv hQd _,
    fun D hD => ?_⟩
  have h2 := hUq' D hD
  simp only [d''] at h2
  have hQD : (Q D : Ω) ≠ 0 := Units.ne_zero _
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp
  linear_combination h2

end PadicSections.G.ThetaVarieties
