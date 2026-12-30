import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.ThirdClause
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.RationalProduct
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Descent
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace SecondClause

open Clauses₂

theorem thetaRestrictionSecondClause_of (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) (hJhL : JhL) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L)
    (hJp : RationalSpanStatement) (hGn : PlaceDivisorTowerClause) (hAc : PlaceDivisorThirdStatement) (hPc : GaloisActionFirstClause) (hAv : PlaceDivisorSixthStatement) : CommonFunctionForSplittings := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T Φ d η i L n A f e hJ hL hn hA hf he Y
  have hPC := ThirdClause.thetaRestrictionThirdClause_of hJh hAv hAc p K k Ω hp hU C hC T Φ d η i L n A f e hJ hL hn hA hf he Y
  have hPvC := hPv p K k Ω hp hU C hC.1
  obtain ⟨L', hL', hLL', hS⟩ := GenericPointReduction.ex_cl hGn hGv hPv hp hU C hC.1 L hL
    ((i Y : C.Dv).support ∪ C.κ.support ∪ {C.inf})
  have hYpt : ∀ W ∈ (i Y : C.Dv).support, C.IsRationalPointOver L' W := fun W hW => hS W (by simp [hW])
  have hκpt : ∀ W ∈ C.κ.support, C.IsRationalPointOver L' W := fun W hW => hS W (by simp [hW])
  have hinf : C.IsRationalPointOver L' C.inf := hS _ (by simp)
  have hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L', σ c = c) → ∀ W, C.IsRationalPointOver L' W → C.gp σ W = W :=
    fun σ hσ W hW => ((hAc p K k Ω hp hU C hC.1).2.2 σ).2.2 L' W hW hσ
  have hFxpt : ∀ X : T.M, T.IsFixedOverSubfield L X → ∀ W ∈ (i X : C.Dv).support, C.IsRationalPointOver L' W := by
    intro X hX W hW
    refine RationalSupport.pt_mono L L' hLL' hPvC W ?_
    refine RationalSupport.supp_pt L (fun V => hPc p K k Ω hp hU C hC.1 L V hL) _ ?_ W hW
    intro σ hσ
    rw [← hJ.2.2.2.2.2.1 σ X, hX σ hσ]
  obtain ⟨P, hP⟩ := (hGv p K k Ω hp hU C hC.1 L').1 hL'.2
  have hGvP := (hGv p K k Ω hp hU C hC.1 L').2 P
  have hgen : ∀ g ∈ C.FunctionSubfieldOver L', g ∈ P.1 := hGvP.1.1 hP
  have hPnot : ¬ C.IsRationalPointOver L' P := GenericPointReduction.gen_not_pt L' P hgen
  have hZP : zZ C T i n A Y P = 0 := by
    have h1 : C.κ P = 0 := by
      by_contra h; exact hPnot (hκpt P (Finsupp.mem_support_iff.2 h))
    have h2 : (i Y : C.Dv) P = 0 := by
      by_contra h; exact hPnot (hYpt P (Finsupp.mem_support_iff.2 h))
    have h4 : (i A : C.Dv) P = 0 := by
      by_contra h; exact hPnot (hFxpt A hA P (Finsupp.mem_support_iff.2 h))
    have h3 : C.pnt C.inf P = 0 := by
      unfold Cv.pnt; rw [Finsupp.single_apply, if_neg]; intro h; exact hPnot (h ▸ hinf)
    unfold zZ; simp [h1, h2, h3, h4]
  have hLd' : ∀ V : C.CurvePlace₂, ∀ (f f' : C.F) (m m' : ℤ),
      V.1.valuation f ≤ V.1.valuation (Φ.t V) ^ (-m) →
      V.1.valuation f' ≤ V.1.valuation (Φ.t V) ^ (-m') →
      C.cf V (Φ.t V) (m + m') (f * f') = C.cf V (Φ.t V) m f * C.cf V (Φ.t V) m' f' ∧
        C.cf V (Φ.t V) m f = C.vl V (f * Φ.t V ^ m) :=
    fun V f f' m m' h1 h2 => hLd p K k Ω hp hU C hC.1 V (Φ.t V) f f' m m' (Φ.ht V) h1 h2
  have key : ∀ Bs : Fin n → T.M, (∀ j, T.IsFixedOverSubfield L (Bs j)) → ∑ j, Bs j = A → ∀ V₀ : C.CurvePlace₂,
      T.ThetaTranslateProduct Bs (Y + e V₀) ≠ 0 → T.ThetaTranslateProduct Bs (Y + e P) ≠ 0 ∧ ∃ G ∈ C.FunctionSubfieldOver L', ∀ V : C.CurvePlace₂,
        T.ThetaTranslateProduct Bs (Y + e V) ≠ 0 →
          f (Y + e V) = ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) ^ n *
            Cv.sg Φ (zZ C T i n A Y) V * C.cf V (Φ.t V) (zZ C T i n A Y V) G ∧
          ∀ t : C.F, B.IsUnif V t → V.1.valuation G ≤ V.1.valuation t ^ (-(zZ C T i n A Y V)) := by
    intro Bs hBs hsum V₀ h0
    have hpt : ∀ j, ∀ W ∈ (CoefficientProduct.zj C T i Y Bs j).support, C.IsRationalPointOver L' W := fun j =>
      FixedDivisorSupport.supp_add _ _ _ (FixedDivisorSupport.supp_add _ _ _ (FixedDivisorSupport.supp_add _ _ _ hκpt hYpt)
        (RationalSupport.forall_mem_support_pnt _ _ hinf)) (hFxpt _ (hBs j))
    have hptY : ∀ j, ∀ W ∈ ((i Y : C.Dv) + (i (Bs j) : C.Dv)).support, C.IsRationalPointOver L' W := fun j =>
      FixedDivisorSupport.supp_add _ _ _ hYpt (hFxpt _ (hBs j))
    obtain ⟨c, hcL, H, hH, hHL, hDn⟩ := FixedDivisorSupport.pa2 hJh hLd hJhL hp hU C hC T Φ d η i n A e hJ he
      Y Bs hsum L' hL' hfix hpt hptY
    have hHinL := Cv.curveDivisor_inL_of_mem_riemannRochSpace hH
    have hH0 : H ≠ 0 := by
      rintro rfl
      apply h0; rw [hDn V₀, ConstantValueCoefficient.laurentCoeff_zero₄ V₀ (Φ.t V₀) (hLd' V₀), mul_zero]
    have hcfP : C.cf P (Φ.t P) (zZ C T i n A Y P) H = C.vl P H := by
      rw [hZP, (hLd' P H 1 0 0 (by simpa using (P.1.valuation_le_one_iff _).2 (hgen H hHL))
        (by simp)).2, zpow_zero, mul_one]
    have hvlP : C.vl P H ≠ 0 := by
      intro hz
      have hu := (hGvP.2.1 hP (C.vl P H) (placeValue_mem_ptF C L' P H hHL (hgen H hHL))).1
      apply hH0
      exact hu.unique ⟨hHL, rfl⟩ ⟨zero_mem _, by rw [hz, ConstantValueCoefficient.placeValue_zero₄]⟩
    have hP0 : T.ThetaTranslateProduct Bs (Y + e P) ≠ 0 := by
      rw [hDn P, hcfP]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _))
        (Units.ne_zero _)) (RationalSupport.frameSign_ne_zero _ _ _)) hvlP
    refine ⟨hP0, ?_⟩
    obtain ⟨φ, hφL, hφ⟩ := ThetaValueDescent.desc hGv hPv hXt hJ8L hJp hGn hp hU C hC T Φ d η i L n A f e
      hJ hf he Y L' hL' hLL' hYpt hinf P hP Bs hBs hsum hP0
    refine ⟨algebraMap Ω C.F c * (φ * H), ?_, fun V hV => ?_⟩
    · exact mul_mem (Subfield.subset_closure (Or.inr ⟨c, hcL, rfl⟩)) (mul_mem hφL hHL)
    · obtain ⟨hφV, hφv⟩ := hφ V hV
      refine ⟨?_, ?_⟩
      · rw [ConstantValueCoefficient.laurentCoeff_algebraMap_mul_mul V (Φ.t V) (hLd' V) c _ hφV (hHinL V (Φ.t V) (Φ.ht V)), ← hφv]
        conv_lhs => rw [← div_mul_cancel₀ (f (Y + e V)) hV]
        rw [hDn V]; ring
      · intro t ht
        have hc1 : V.1.valuation (algebraMap Ω C.F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
        have hφ1 : V.1.valuation φ ≤ 1 := (V.1.valuation_le_one_iff _).2 hφV
        rw [map_mul, map_mul]
        calc V.1.valuation (algebraMap Ω C.F c) * (V.1.valuation φ * V.1.valuation H)
            ≤ 1 * (1 * V.1.valuation t ^ (-(zZ C T i n A Y V))) :=
              mul_le_mul' hc1 (mul_le_mul' hφ1 (hHinL V t ht))
          _ = _ := by simp
  have uniq : ∀ G ∈ C.FunctionSubfieldOver L', ∀ G' ∈ C.FunctionSubfieldOver L',
      f (Y + e P) = ((Additive.toMul (η (i (e P))) : Ωˣ) : Ω) ^ n *
        Cv.sg Φ (zZ C T i n A Y) P * C.cf P (Φ.t P) (zZ C T i n A Y P) G →
      f (Y + e P) = ((Additive.toMul (η (i (e P))) : Ωˣ) : Ω) ^ n *
        Cv.sg Φ (zZ C T i n A Y) P * C.cf P (Φ.t P) (zZ C T i n A Y P) G' → G = G' := by
    intro G hG G' hG' h1 h2
    have hE : ((Additive.toMul (η (i (e P))) : Ωˣ) : Ω) ^ n * Cv.sg Φ (zZ C T i n A Y) P ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (RationalSupport.frameSign_ne_zero _ _ _)
    have hc := mul_left_cancel₀ hE (h1.symm.trans h2)
    have hb : ∀ g ∈ C.FunctionSubfieldOver L', P.1.valuation g ≤ P.1.valuation (Φ.t P) ^ (-(0 : ℤ)) := fun g hg => by
      simpa using (P.1.valuation_le_one_iff _).2 (hgen g hg)
    rw [hZP, (hLd' P G 1 0 0 (hb G hG) (by simp)).2, (hLd' P G' 1 0 0 (hb G' hG') (by simp)).2,
      zpow_zero, mul_one, mul_one] at hc
    exact (hGvP.2.1 hP (C.vl P G) (placeValue_mem_ptF C L' P G hG (hgen G hG))).1.unique
      ⟨hG, rfl⟩ ⟨hG', hc.symm⟩
  obtain ⟨B0, hB0, hs0, hn0⟩ := hPC P
  obtain ⟨hP0', G0, hG0L, hG0⟩ := key B0 hB0 hs0 P hn0
  refine ⟨G0, ?_, fun Bs hBs hsum V hV => ?_⟩
  · apply Submodule.subset_span
    intro V t ht
    obtain ⟨BV, hBV, hsV, hnV⟩ := hPC V
    obtain ⟨hPV, GV, hGVL, hGV⟩ := key BV hBV hsV V hnV
    have hGe : GV = G0 := uniq GV hGVL G0 hG0L (hGV P hPV).1 (hG0 P hP0').1
    rw [← hGe]; exact (hGV V hnV).2 t ht
  · obtain ⟨hPB, GB, hGBL, hGB⟩ := key Bs hBs hsum V hV
    have hGe : GB = G0 := uniq GB hGBL G0 hG0L (hGB P hPB).1 (hG0 P hP0').1
    rw [← hGe]; exact (hGB V hV).1

theorem thetaRestriction_of_clauses (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) (hJhL : JhL) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L)
    (hJp : RationalSpanStatement) (hGn : PlaceDivisorTowerClause) (hAc : PlaceDivisorThirdStatement) (hPc : GaloisActionFirstClause) (hAv : PlaceDivisorSixthStatement) : J1v :=
  glue (thetaRestrictionSecondClause_of hJh hLd hJhL hGv hPv hXt hJ8L hJp hGn hAc hPc hAv) (ThirdClause.thetaRestrictionThirdClause_of hJh hAv hAc)

end SecondClause

end PadicSections.G.ThetaVarieties
