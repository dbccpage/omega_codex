import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.NonvanishingTranslate

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace UniformizerValuationRelation

open Clauses₂ ThetaSectionDivisor

theorem unif_val_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {V : C.CurvePlace₂}
    {t t' : C.F} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem exists_coefficient_relation_theta_level_one (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) (hJhL : JhL) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L)
    (hJp : RationalSpanStatement) (hGn : PlaceDivisorTowerClause) (hAc : PlaceDivisorThirdStatement) (hPc : GaloisActionFirstClause) (hAv : PlaceDivisorSixthStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (T : ThetaVarietyData K Ω) (Φ : C.Frm)
    (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (L : IntermediateField K Ω) (A : T.M) (f : T.M → Ω) (e : C.CurvePlace₂ → T.M)
    (hJ : C.IsJacobianData (k0 K k Ω) T Φ d η i) (hL : IsAlgClosedFiniteTrdeg L) (hA : T.IsFixedOverSubfield L A) (hf : f ∈ T.LevelOneThetaSections L A)
    (he : ∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) (Y : T.M) :
    ∃ h : C.F, Cv.IsLeadingCoeffRepresentative Φ (dd C T i η A f) (zZ C T i 1 A Y) h := by
  have : IsAlgClosed Ω := hU.2.2.1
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
  have hz0 : ∀ X : C.Dv, (∀ W ∈ X.support, C.IsRationalPointOver L' W) → X P = 0 := fun X hX => by
    by_contra h; exact hPnot (hX P (Finsupp.mem_support_iff.2 h))
  have hptW : ∀ W ∈ (C.κ + (i Y : C.Dv) + C.pnt C.inf).support, C.IsRationalPointOver L' W :=
    FixedDivisorSupport.supp_add _ _ _ (FixedDivisorSupport.supp_add _ _ _ hκpt hYpt) (RationalSupport.forall_mem_support_pnt _ _ hinf)
  have hZpt : ∀ Bm : T.M, T.IsFixedOverSubfield L Bm → ∀ W ∈ (zZ C T i 1 Bm Y).support, C.IsRationalPointOver L' W := by
    intro Bm hB
    unfold zZ; rw [one_smul]; exact FixedDivisorSupport.supp_add _ _ _ hptW (hFxpt Bm hB)
  have hLd' : ∀ V : C.CurvePlace₂, ∀ (f f' : C.F) (m m' : ℤ),
      V.1.valuation f ≤ V.1.valuation (Φ.t V) ^ (-m) →
      V.1.valuation f' ≤ V.1.valuation (Φ.t V) ^ (-m') →
      C.cf V (Φ.t V) (m + m') (f * f') = C.cf V (Φ.t V) m f * C.cf V (Φ.t V) m' f' ∧
        C.cf V (Φ.t V) m f = C.vl V (f * Φ.t V ^ m) :=
    fun V f f' m m' h1 h2 => hLd p K k Ω hp hU C hC.1 V (Φ.t V) f f' m m' (Φ.ht V) h1 h2
  have hb : ∀ g ∈ C.FunctionSubfieldOver L', P.1.valuation g ≤ P.1.valuation (Φ.t P) ^ (-(0 : ℤ)) := fun g hg => by
    simpa using (P.1.valuation_le_one_iff _).2 (hgen g hg)
  have key : ∀ Bm : T.M, T.IsFixedOverSubfield L Bm → ∀ V₀ : C.CurvePlace₂, T.ϑ (Y + e V₀ + Bm) ≠ 0 →
      T.ϑ (Y + e P + Bm) ≠ 0 ∧ ∃ Kb ∈ C.FunctionSubfieldOver L', ∀ V : C.CurvePlace₂, T.ϑ (Y + e V + Bm) ≠ 0 →
        f (Y + e V) = ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) *
            Cv.sg Φ (zZ C T i 1 A Y) V * C.cf V (Φ.t V) (zZ C T i 1 A Y V) Kb ∧
          ∀ t : C.F, B.IsUnif V t → V.1.valuation Kb ≤ V.1.valuation t ^ (-(zZ C T i 1 A Y V)) := by
    intro Bm hB V₀ h0
    have hAB : T.IsFixedOverSubfield L (A + Bm) := fun σ hσ => by rw [smul_add, hA σ hσ, hB σ hσ]
    have hFB := hf Bm hB
    obtain ⟨G, hG2, hGL, hGf⟩ := RationalSection.pb2 hJh hLd hJhL hGv hPv hXt hJ8L hJp hGn hAc hPc hAv
      hp hU C hC T Φ d η i L 2 (A + Bm) _ e hJ hL le_rfl hAB hFB he Y L' hL' hLL' hYpt hκpt hinf
    have hPCB := ThirdClause.thetaRestrictionThirdClause_of hJh hAv hAc p K k Ω hp hU C hC T Φ d η i L 2 (A + Bm) _ e hJ hL
      le_rfl hAB hFB he Y
    have hHasAllGauges : ∀ V : C.CurvePlace₂, f (Y + e V) * T.ϑ (Y + e V + Bm) =
        ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) ^ 2 * Cv.sg Φ (zZ C T i 2 (A + Bm) Y) V *
          C.cf V (Φ.t V) (zZ C T i 2 (A + Bm) Y V) G := fun V => by
      obtain ⟨Bs, hBs, hs, hn⟩ := hPCB V
      exact hGf Bs hBs hs V hn
    obtain ⟨c, hcL, H, hH, hHL, hDn⟩ := FixedDivisorSupport.pa2 hJh hLd hJhL hp hU C hC T Φ d η i 1 Bm e hJ
      he Y (fun _ => Bm) (by simp) L' hL' hfix
      (fun _ => FixedDivisorSupport.supp_add _ _ _ hptW (hFxpt Bm hB))
      (fun _ => FixedDivisorSupport.supp_add _ _ _ hYpt (hFxpt Bm hB))
    have hth : ∀ V : C.CurvePlace₂, T.ϑ (Y + e V + Bm) = ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) * (c : Ω) *
        Cv.sg Φ (zZ C T i 1 Bm Y) V * C.cf V (Φ.t V) (zZ C T i 1 Bm Y V) H := by
      intro V
      have h1 := hDn V
      unfold ThetaVarietyData.ThetaTranslateProduct at h1
      rwa [Fin.prod_univ_one, pow_one] at h1
    have hHinL := Cv.curveDivisor_inL_of_mem_riemannRochSpace hH
    have hc0 : (c : Ω) ≠ 0 := Units.ne_zero c
    have hH0 : H ≠ 0 := by
      rintro rfl; apply h0; rw [hth V₀, ConstantValueCoefficient.laurentCoeff_zero₄ V₀ _ (hLd' V₀), mul_zero]
    have hZB_P : zZ C T i 1 Bm Y P = 0 := hz0 _ (hZpt Bm hB)
    have hP0 : T.ϑ (Y + e P + Bm) ≠ 0 := by
      rw [hth P, hZB_P, (hLd' P H 1 0 0 (hb H hHL) (by simp)).2, zpow_zero, mul_one]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero _) hc0) (RationalSupport.frameSign_ne_zero _ _ _)) ?_
      intro hz
      have hu := (hGvP.2.1 hP (C.vl P H) (placeValue_mem_ptF C L' P H hHL (hgen H hHL))).1
      exact hH0 (hu.unique ⟨hHL, rfl⟩ ⟨zero_mem _, by rw [hz, ConstantValueCoefficient.placeValue_zero₄]⟩)
    refine ⟨hP0, G / (algebraMap Ω C.F c * H),
      div_mem hGL (mul_mem (Subfield.subset_closure (Or.inr ⟨c, hcL, rfl⟩)) hHL), fun V hV => ?_⟩
    have ht := Φ.ht V
    have hcfH : C.cf V (Φ.t V) (zZ C T i 1 Bm Y V) H ≠ 0 := by
      intro hz; apply hV; rw [hth V, hz, mul_zero]
    have hvH := ExactOrderQuotient.exact_ord V (Φ.t V) ht
      ((hLd' V H 1 (zZ C T i 1 Bm Y V) 0 (hHinL V _ ht) (by simp)).2) (hHinL V _ ht) hcfH
    have hvcH : V.1.valuation (algebraMap Ω C.F c * H) = V.1.valuation (Φ.t V) ^ (-(zZ C T i 1 Bm Y V)) := by
      rw [map_mul, ConstantValueCoefficient.val_const V hc0, one_mul, hvH]
    have hZ2 : zZ C T i 2 (A + Bm) Y = zZ C T i 1 Bm Y + zZ C T i 1 A Y := by
      unfold zZ; simp only [map_add, AddSubgroup.coe_add, two_smul, one_smul]; abel
    have hKb : ∀ t : C.F, B.IsUnif V t → V.1.valuation (G / (algebraMap Ω C.F c * H)) ≤
        V.1.valuation t ^ (-(zZ C T i 1 A Y V)) := by
      intro t' ht'
      rw [← unif_val_eq ht ht']
      refine ExactOrderQuotient.quot_le V (Φ.t V) ht ?_ hvcH
      have h1 := Cv.curveDivisor_inL_of_mem_riemannRochSpace hG2 V (Φ.t V) ht
      rwa [hZ2, Finsupp.add_apply] at h1
    refine ⟨?_, hKb⟩
    have hGeq : G = (algebraMap Ω C.F c * H) * (G / (algebraMap Ω C.F c * H)) :=
      (mul_div_cancel₀ G (mul_ne_zero ((map_ne_zero _).2 hc0) hH0)).symm
    have hcf2 : C.cf V (Φ.t V) (zZ C T i 2 (A + Bm) Y V) G = (c : Ω) *
        C.cf V (Φ.t V) (zZ C T i 1 Bm Y V) H *
          C.cf V (Φ.t V) (zZ C T i 1 A Y V) (G / (algebraMap Ω C.F c * H)) := by
      rw [hZ2, Finsupp.add_apply]
      conv_lhs => rw [hGeq]
      rw [(hLd' V _ _ _ _ (le_of_eq hvcH) (hKb _ ht)).1]
      rw [show algebraMap Ω C.F c * H = algebraMap Ω C.F c * (1 * H) by ring,
        ConstantValueCoefficient.laurentCoeff_algebraMap_mul_mul V (Φ.t V) (hLd' V) (c : Ω) _ (one_mem _) (hHinL V _ ht), RiemannRochSpaceProducts.placeValue_one₇,
        mul_one]
    have hsg : Cv.sg Φ (zZ C T i 2 (A + Bm) Y) V =
        Cv.sg Φ (zZ C T i 1 Bm Y) V * Cv.sg Φ (zZ C T i 1 A Y) V := by
      rw [hZ2, RiemannRochSpaceProducts.frameSign_add]
    have h1 := hHasAllGauges V
    rw [hcf2, hsg] at h1
    have h2 := hth V
    rw [h2] at hV h1
    apply mul_right_cancel₀ hV
    rw [h1]; ring
  obtain ⟨B0, hB0, hB0n⟩ := ex_good hJh hAv hAc hp hU C hC T Φ d η i L e hJ hL he Y P
  obtain ⟨hP0, K0, hK0L, hK0⟩ := key B0 hB0 P hB0n
  have hZ_P : zZ C T i 1 A Y P = 0 := hz0 _ (hZpt A hA)
  have uniq : ∀ Kb ∈ C.FunctionSubfieldOver L', f (Y + e P) = ((Additive.toMul (η (i (e P))) : Ωˣ) : Ω) *
      Cv.sg Φ (zZ C T i 1 A Y) P * C.cf P (Φ.t P) (zZ C T i 1 A Y P) Kb → Kb = K0 := by
    intro Kb hKb h1
    have hE : ((Additive.toMul (η (i (e P))) : Ωˣ) : Ω) * Cv.sg Φ (zZ C T i 1 A Y) P ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (RationalSupport.frameSign_ne_zero _ _ _)
    have hc := mul_left_cancel₀ hE (h1.symm.trans (hK0 P hP0).1)
    rw [hZ_P, (hLd' P Kb 1 0 0 (hb Kb hKb) (by simp)).2, (hLd' P K0 1 0 0 (hb K0 hK0L) (by simp)).2,
      zpow_zero, mul_one, mul_one] at hc
    exact (hGvP.2.1 hP (C.vl P Kb) (placeValue_mem_ptF C L' P Kb hKb (hgen Kb hKb))).1.unique
      ⟨hKb, rfl⟩ ⟨hK0L, hc.symm⟩
  have hK : ∀ V : C.CurvePlace₂, f (Y + e V) = ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) *
        Cv.sg Φ (zZ C T i 1 A Y) V * C.cf V (Φ.t V) (zZ C T i 1 A Y V) K0 ∧
      ∀ t : C.F, B.IsUnif V t → V.1.valuation K0 ≤ V.1.valuation t ^ (-(zZ C T i 1 A Y V)) := by
    intro V
    obtain ⟨BV, hBV, hBVn⟩ := ex_good hJh hAv hAc hp hU C hC T Φ d η i L e hJ hL he Y V
    obtain ⟨hPV, KV, hKVL, hKV⟩ := key BV hBV V hBVn
    rw [← uniq KV hKVL (hKV P hPV).1]
    exact hKV V hBVn
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = ((Additive.toMul (η (i Y + i A)) : Ωˣ) : Ω) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact Units.ne_zero _
  refine ⟨algebraMap Ω C.F u⁻¹ * K0, ?_, fun V => ?_⟩
  · apply Submodule.subset_span
    intro V t ht
    rw [map_mul, ConstantValueCoefficient.val_const V (inv_ne_zero hu0), one_mul]
    exact (hK V).2 t ht
  · have hZV : zZ C T i 1 A Y - C.pnt V = C.κ + (i (Y + e V) : C.Dv) + (i A : C.Dv) := by
      unfold zZ; rw [one_smul, map_add, AddSubgroup.coe_add, he V]; abel
    have hiV : i (Y + e V) + i A = i (e V) + (i Y + i A) := by rw [map_add]; abel
    have hEV : ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    rw [hZV, dd_translate_eq_div, hiV, map_add, toMul_add, Units.val_mul, ← hu, (hK V).1,
      show algebraMap Ω C.F u⁻¹ * K0 = algebraMap Ω C.F u⁻¹ * (1 * K0) by ring,
      ConstantValueCoefficient.laurentCoeff_algebraMap_mul_mul V (Φ.t V) (hLd' V) u⁻¹ _ (one_mem _) ((hK V).2 _ (Φ.ht V)),
      RiemannRochSpaceProducts.placeValue_one₇]
    field_simp

end UniformizerValuationRelation

end PadicSections.G.ThetaVarieties
