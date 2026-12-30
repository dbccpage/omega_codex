import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionsFinite.SpanPeriodicity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaVanishing

open Clauses₂

theorem vanish (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) (hJhL : JhL) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L)
    (hJp : RationalSpanStatement) (hGn : PlaceDivisorTowerClause) (hAc : PlaceDivisorThirdStatement) (hPc : GaloisActionFirstClause) (hAv : PlaceDivisorSixthStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (T : ThetaVarietyData K Ω) (Φ : C.Frm)
    (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (hJ : C.IsJacobianData (k0 K k Ω) T Φ d η i) (L : IntermediateField K Ω) (n : ℕ) (A : T.M)
    (hL : IsAlgClosedFiniteTrdeg L) (hA : T.IsFixedOverSubfield L A) (hn : 2 ≤ n) (e : C.CurvePlace₂ → T.M)
    (he : ∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) (he0 : e C.inf = 0)
    (Q : ℕ → C.CurvePlace₂) (hQi : Function.Injective Q) (f : T.M → Ω)
    (hf : f ∈ Submodule.span L (T.Sec L n A))
    (hz : ∀ a : Fin C.g → Fin (n * C.g + 1), f (∑ j, e (Q (a j))) = 0) : ∀ X, f X = 0 := by
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, -, -, -, -, -, -, -, -, hκd, -⟩ := hC.1
  have hd1 : ∀ W : C.CurvePlace₂, B.degHom Ω C.F (C.pnt W) = 1 :=
    Cv.deg_single_one_of_place_deg_one₂ (fun W => PadicSections.V.CPDeg1_main Ω C.F hF W)
  have hA0 : B.degHom Ω C.F (i A : C.Dv) = 0 := (i A).2
  have hJ1 := thetaRestriction_of hJh hLd hJhL hGv hPv hXt hJ8L hJp hGn hAc hPc hAv
  have hCf := laurentExpansion_Cf_holds p K k Ω hp hU C hC.1
  have hrep := SectionSpanPeriodicity.span_rep (fun V t ht => (hCf V t ht).2.1) Φ.t Φ.ht e
    (fun V => ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) ^ n) (fun Y => zZ C T i n A Y)
    (fun Y V => Cv.sg Φ (zZ C T i n A Y) V) L (T.Sec L n A)
    (fun g hg Y => hJ1 p K k Ω hp hU C hC T Φ d η i L n A g e hJ hL hn hA hg he Y) f hf
  have hdegZ : ∀ Y, (zZ C T i n A Y).deg < ((n * C.g + 1 : ℕ) : ℤ) := by
    intro Y
    have h2 : B.degHom Ω C.F (i Y : C.Dv) = 0 := (i Y).2
    change B.degHom Ω C.F (n • (C.κ + (i Y : C.Dv) + C.pnt C.inf) + (i A : C.Dv)) < _
    rw [map_add, map_nsmul, map_add, map_add, h2, hd1, hA0]
    change n • (C.κ.deg + 0 + 1) + 0 < _
    rw [hκd, nsmul_eq_mul]; push_cast; ring_nf; linarith
  have hS : ∀ r : ℕ, r ≤ C.g → ∀ w : Fin C.g → C.CurvePlace₂,
      (∀ j : Fin C.g, r ≤ j.val → ∃ b : Fin (n * C.g + 1), w j = Q b) → f (∑ j, e (w j)) = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ w hw
      choose b hb using fun j => hw j (Nat.zero_le _)
      have hwb : w = fun j => Q (b j) := funext hb
      rw [hwb]; exact hz b
    | succ r ih =>
      intro hr w hw
      obtain ⟨G, hG, hGf⟩ := hrep (∑ j ∈ Finset.univ.erase (⟨r, by omega⟩ : Fin C.g), e (w j))
      have hsum : ∀ V, ∑ j ∈ Finset.univ.erase (⟨r, by omega⟩ : Fin C.g), e (w j) + e V =
          ∑ j, e (Function.update w ⟨r, by omega⟩ V j) := by
        intro V
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, by omega⟩ : Fin C.g))]
        simp only [Function.update_self]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hzQ : ∀ b : Fin (n * C.g + 1), C.cf (Q b) (Φ.t (Q b))
          (zZ C T i n A (∑ j ∈ Finset.univ.erase (⟨r, by omega⟩ : Fin C.g), e (w j)) (Q b)) G = 0 := by
        intro b
        have h2 := ih (by omega) (Function.update w ⟨r, by omega⟩ (Q b)) (fun j hj => by
          by_cases hj0 : j = ⟨r, by omega⟩
          · rw [hj0, Function.update_self]; exact ⟨b, rfl⟩
          · rw [Function.update_of_ne hj0]
            exact hw j (by
              have : j.val ≠ r := fun h => hj0 (Fin.ext h)
              omega))
        have h1 := hGf (Q b)
        rw [hsum, h2] at h1
        have hE : ((Additive.toMul (η (i (e (Q b)))) : Ωˣ) : Ω) ^ n *
            Cv.sg Φ (zZ C T i n A (∑ j ∈ Finset.univ.erase (⟨r, by omega⟩ : Fin C.g), e (w j))) (Q b) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (RationalSupport.frameSign_ne_zero _ _ _)
        exact (mul_eq_zero.1 h1.symm).resolve_left hE
      have hG0 : G = 0 := EffectiveDecomposition.eq_zero_of_deg_lt_card_zeros hF (fun V t ht => (hCf V t ht).2.2.1) Φ.t Φ.ht hG
        (fun b : Fin (n * C.g + 1) => Q b) (hQi.comp Fin.val_injective) (hdegZ _) hzQ
      have h1 := hGf (w ⟨r, by omega⟩)
      rw [hG0, ConstantValueCoefficient.laurentCoeff_zero₄ _ _ (fun f f' m m' h1 h2 =>
        hLd p K k Ω hp hU C hC.1 _ _ f f' m m' (Φ.ht _) h1 h2), mul_zero, hsum,
        Function.update_eq_self] at h1
      exact h1
  intro X
  obtain ⟨w, y, hy, hXy⟩ := SectionSpanPeriodicity.jacobi hC.1 (i X : C.Dv) (i X).2
  have hyD : y ∈ B.DegreeZeroDivisors Ω C.F := by
    obtain ⟨h, h0, hD⟩ := hy
    exact LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ inferInstance hC.1 h0 hD
  obtain ⟨Yl, hYl⟩ : ∃ Yl : T.M, (i Yl : C.Dv) = y := ⟨i.symm ⟨y, hyD⟩, by simp⟩
  have hΛ : Yl ∈ T.Λ := (hJ.2.2.2.2.1 Yl).2 (by rw [hYl]; exact hy)
  have hXY : X + Yl = ∑ j, e (w j) := by
    apply i.injective; apply Subtype.ext
    rw [map_add, AddSubgroup.coe_add, hYl, hXy, map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [he]
  have hfXY : f (X + Yl) = 0 := by
    rw [hXY]; exact hS C.g le_rfl w (fun j hj => absurd j.2 (by omega))
  obtain ⟨Bs, hBs, hBss, hBsn⟩ := ThirdClause.thetaRestrictionThirdClause_of hJh hAv hAc p K k Ω hp hU C hC T Φ d η i L n A 0 e
    hJ hL hn hA (ExactOrderQuotient.zero_sec T L n A) he X C.inf
  rw [he0, add_zero] at hBsn
  have hper := SectionSpanPeriodicity.span_per L (T.Sec L n A) (X + Yl) X (T.ThetaTranslateProduct Bs (X + Yl)) (T.ThetaTranslateProduct Bs X)
    (L ⊔ T.fl X) le_sup_left (fun g hg => ⟨((hg Bs hBs hBss).1 X hBsn).2.1 Yl hΛ,
      ((hg Bs hBs hBss).1 X hBsn).1⟩) f hf
  rw [hfXY, zero_div] at hper
  exact (div_eq_zero_iff.1 hper.1.symm).resolve_right hBsn

end ThetaVanishing

end PadicSections.G.ThetaVarieties
