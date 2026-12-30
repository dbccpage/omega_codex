import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.ConstantRatio
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.DivisorCharacter
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.RiemannRochProducts

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem βZ_neg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Φ : C.Frm)
    (y Z : C.Dv) : FrameSignBilinear.βZ Φ (-y) Z = -FrameSignBilinear.βZ Φ y Z := by
  have h := FrameSignBilinear.signExponentForm_add_left Φ y (-y) Z
  have h0 : FrameSignBilinear.βZ Φ (y + -y) Z = 0 := by
    rw [add_neg_cancel]
    unfold FrameSignBilinear.βZ FrameSignBilinear.sZ
    simp
  omega

theorem neg_one_zpow_signExponentForm_eq_prod {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Φ : C.Frm)
    (y X : C.Dv) : (-1 : Ω) ^ FrameSignBilinear.βZ Φ y X = X.prod fun V n => Cv.sg Φ y V ^ n := by
  unfold FrameSignBilinear.βZ Finsupp.sum Finsupp.prod
  rw [← DivisorProductCharacter.prod_const (by norm_num : (-1 : Ω) ≠ 0)]
  refine Finset.prod_congr rfl fun V _ => ?_
  show (-1 : Ω) ^ (X V * FrameSignBilinear.sZ Φ y V) = Cv.sg Φ y V ^ X V
  rw [FrameSignBilinear.frameSign_eq_neg_one_zpow, ← zpow_mul, mul_comm (X V)]

theorem j2_of (hJh : PlaceDivisorSeventhStatement) (hUq : PlaceDivisorEighthStatement) : J2 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d hd
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hy : ∀ y : ↥(B.Prin Ω C.F), ∃ f : C.F, f ≠ 0 ∧ B.IsDivOf Ω C.F f (y : C.Dv) := fun y => y.2
  let fy : ↥(B.Prin Ω C.F) → C.F := fun y => Classical.choose (hy y)
  have hfy : ∀ y, fy y ≠ 0 ∧ B.IsDivOf Ω C.F (fy y) (y : C.Dv) := fun y => Classical.choose_spec (hy y)
  have hsg : ∀ (Y : C.Dv) (V : C.CurvePlace₂), Cv.sg Φ Y V ≠ 0 := fun Y V => by
    rw [FrameSignBilinear.frameSign_eq_neg_one_zpow]; exact zpow_ne_zero _ (by norm_num)
  have hl : ∀ (y : ↥(B.Prin Ω C.F)) (V : C.CurvePlace₂), C.lead Φ V y (fy y) ≠ 0 := fun y V =>
    LeadingCoefficientPrincipal.lead_ne hc Φ V (hfy y).1 (hfy y).2
  let w : ↥(B.Prin Ω C.F) → C.CurvePlace₂ → Ω := fun y V => C.lead Φ V y (fy y) * Cv.sg Φ (y : C.Dv) V
  have hw : ∀ y V, w y V ≠ 0 := fun y V => mul_ne_zero (hl y V) (hsg _ V)
  have hind : ∀ (y : ↥(B.Prin Ω C.F)) (f : C.F) (X : C.Dv), f ≠ 0 → B.IsDivOf Ω C.F f y →
      X ∈ B.DegreeZeroDivisors Ω C.F →
      (X.prod fun V n => (C.lead Φ V y f * Cv.sg Φ (y : C.Dv) V) ^ n) = X.prod fun V n => w y V ^ n := by
    intro y f X hf hD hX
    obtain ⟨a, ha, e⟩ := DivisorOfProductInverse.const_ratio hC (hfy y).1 hf (hfy y).2 hD
    rw [e]
    have e2 : (fun V (n : ℤ) => (C.lead Φ V y (a • fy y) * Cv.sg Φ (y : C.Dv) V) ^ n) =
        fun V (n : ℤ) => ((fun _ => a) V * w y V) ^ n := by
      funext V n
      rw [DivisorOfProductInverse.lead_smul hc Φ V a]
      simp only [w]
      ring
    refine (congrArg (Finsupp.prod X) e2).trans ?_
    rw [DivisorProductCharacter.divisor_prod_mul_zpow]
    have e3 := DivisorProductCharacter.divisor_prod_const_zpow_eq_one_of_deg_zero hc Φ ha hX
    rw [e3, one_mul]
  let χ : ↥(B.Prin Ω C.F) →+ ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ :=
    { toFun := fun y => (DivisorProductCharacter.divisorCharacter (w y) (hw y)).comp (B.DegreeZeroDivisors Ω C.F).subtype
      map_zero' := by
        refine AddMonoidHom.ext fun X => ?_
        apply Additive.toMul.injective
        ext
        show (X : C.Dv).prod (fun V n => w 0 V ^ n) = 1
        have h1 : B.IsDivOf Ω C.F (1 : C.F) ((0 : ↥(B.Prin Ω C.F)) : C.Dv) := by
          intro V t ht; simp
        rw [← hind 0 1 X one_ne_zero h1 X.2]
        have e : ∀ V, C.lead Φ V ((0 : ↥(B.Prin Ω C.F)) : C.Dv) 1 * Cv.sg Φ ((0 : ↥(B.Prin Ω C.F)) : C.Dv) V = 1 := by
          intro V
          rw [ZeroMemClass.coe_zero, RiemannRochSpaceProducts.frameSign_zero, mul_one]
          unfold Cv.lead
          rw [Finsupp.zero_apply, neg_zero]
          exact UnitConstantCoefficient.laurent_constantCoeff_one hc (Φ.ht V)
        simp only [e, one_zpow]
        simp [Finsupp.prod]
      map_add' := by
        intro y y'
        refine AddMonoidHom.ext fun X => ?_
        apply Additive.toMul.injective
        ext
        show (X : C.Dv).prod (fun V n => w (y + y') V ^ n) =
          (X : C.Dv).prod (fun V n => w y V ^ n) * (X : C.Dv).prod (fun V n => w y' V ^ n)
        have hD2 : B.IsDivOf Ω C.F (fy y * fy y') ((y + y' : ↥(B.Prin Ω C.F)) : C.Dv) := by
          rw [AddSubgroup.coe_add]; exact DivisorOfProductInverse.divOf_mul (hfy y).2 (hfy y').2
        rw [← hind (y + y') _ X (mul_ne_zero (hfy y).1 (hfy y').1) hD2 X.2, ← DivisorProductCharacter.divisor_prod_mul_zpow]
        congr 1
        funext V n
        rw [AddSubgroup.coe_add, DivisorOfProductInverse.leadingCoeff_add_mul_of_isDivOf hc Φ V (hfy y).2 (hfy y').2, RiemannRochSpaceProducts.frameSign_add]
        simp only [w]
        ring }
  have hsh : ∀ y : ↥(B.Prin Ω C.F), ∃ a : Ω, a ≠ 0 ∧ ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 →
      d (D - -(y : C.Dv)) = a * (∏ V ∈ D.support, C.lead Φ V (-(y : C.Dv)) (fy y)⁻¹ ^ D V)⁻¹ *
        (-1 : Ω) ^ FrameSignBilinear.βZ Φ (-(y : C.Dv)) D * d D := fun y =>
    NegInverseShift.shift hJh hUq hp hU hC hd (inv_ne_zero (hfy y).1) (DivisorOfProductInverse.divOf_inv (hfy y).2)
  let ay : ↥(B.Prin Ω C.F) → Ω := fun y => Classical.choose (hsh y)
  have hay : ∀ y, ay y ≠ 0 ∧ _ := fun y => Classical.choose_spec (hsh y)
  have hPk : ∀ y : ↥(B.Prin Ω C.F), (C.κ.prod fun V n => C.lead Φ V y (fy y) ^ n) ≠ 0 := fun y =>
    DivisorProductCharacter.divisor_prod_zpow_ne_zero _ (hl y) _
  refine ⟨fun y => Units.mk0 (ay y * (C.κ.prod fun V n => C.lead Φ V y (fy y) ^ n) *
      (-1 : Ω) ^ FrameSignBilinear.βZ Φ y C.κ)
      (mul_ne_zero (mul_ne_zero (hay y).1 (hPk y)) (zpow_ne_zero _ (by norm_num))), χ, ?_, ?_⟩
  · intro X y
    have hX0 : (X : C.Dv).deg = 0 := AddMonoidHom.mem_ker.1 X.2
    have hDdeg : (C.κ + (X : C.Dv)).deg = (C.g : ℤ) - 1 := by
      have := (B.degHom Ω C.F).map_add C.κ X
      change (C.κ + (X : C.Dv)).deg = C.κ.deg + (X : C.Dv).deg at this
      rw [this, hX0, add_zero]
      exact hC.2.2.2.2.2.2.2.2.2.1
    have h1 := (hay y).2 (C.κ + X) hDdeg
    rw [sub_neg_eq_add] at h1
    rw [h1]
    have hinv : ∀ V, C.lead Φ V (-(y : C.Dv)) (fy y)⁻¹ = (C.lead Φ V y (fy y))⁻¹ := fun V =>
      eq_inv_of_mul_eq_one_left (DivisorOfProductInverse.lead_inv hc Φ V (hfy y).1 (hfy y).2)
    have hPinv : (∏ V ∈ (C.κ + (X : C.Dv)).support,
        C.lead Φ V (-(y : C.Dv)) (fy y)⁻¹ ^ (C.κ + (X : C.Dv)) V)⁻¹ =
        (C.κ.prod fun V n => C.lead Φ V y (fy y) ^ n) *
          ((X : C.Dv).prod fun V n => C.lead Φ V y (fy y) ^ n) := by
      simp_rw [hinv, inv_zpow, Finset.prod_inv_distrib, inv_inv]
      exact DivisorProductCharacter.divisor_prod_zpow_add _ (hl y) C.κ X
    have hsgn : (-1 : Ω) ^ FrameSignBilinear.βZ Φ (-(y : C.Dv)) (C.κ + (X : C.Dv)) =
        (-1 : Ω) ^ FrameSignBilinear.βZ Φ y C.κ * ((X : C.Dv).prod fun V n => Cv.sg Φ y V ^ n) := by
      rw [FrameSignBilinear.signExponentForm_add_right, βZ_neg, βZ_neg, zpow_add₀ (by norm_num), zpow_neg,
        zpow_neg, NegInverseShift.negInv, NegInverseShift.negInv, neg_one_zpow_signExponentForm_eq_prod Φ (y : C.Dv) (X : C.Dv)]
    have hchi : ((Additive.toMul (χ y X) : Ωˣ) : Ω) =
        ((X : C.Dv).prod fun V n => C.lead Φ V y (fy y) ^ n) *
          ((X : C.Dv).prod fun V n => Cv.sg Φ y V ^ n) := by
      show (X : C.Dv).prod (fun V n => w y V ^ n) = _
      exact DivisorProductCharacter.divisor_prod_mul_zpow _ _ _
    rw [hPinv, hsgn, hchi, Units.val_mk0]
    ring
  · intro f y X hf hD
    show ((Additive.toMul (DivisorProductCharacter.divisorCharacter (w y) (hw y) X) : Ωˣ) : Ω) = _
    rw [DivisorProductCharacter.val_divisorCharacter]
    exact (hind y f X hf hD X.2).symm

end PadicSections.G.ThetaVarieties
