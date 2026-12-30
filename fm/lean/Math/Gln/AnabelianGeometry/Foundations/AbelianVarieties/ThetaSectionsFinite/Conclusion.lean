import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionsFinite.VanishingOnGrid

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Conclusion₃

theorem main (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) (hJhL : JhL) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L)
    (hJp : RationalSpanStatement) (hGn : PlaceDivisorTowerClause) (hAc : PlaceDivisorThirdStatement) (hPc : GaloisActionFirstClause) (hAv : PlaceDivisorSixthStatement) : JacobianThirteenthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT
  obtain ⟨Φ, d, η, i, hJ0⟩ := hT
  have hJ : C.IsJacobianData (k0 K k Ω) T Φ d η i := hJ0
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, -, -, -, -, -, -, hinf0, -, -, -⟩ := hC.1
  have hd1 : ∀ W : C.CurvePlace₂, B.degHom Ω C.F (C.pnt W) = 1 :=
    Cv.deg_single_one_of_place_deg_one₂ (fun W => PadicSections.V.CPDeg1_main Ω C.F hF W)
  have hmemE : ∀ V : C.CurvePlace₂, C.pnt C.inf - C.pnt V ∈ B.DegreeZeroDivisors Ω C.F := fun V => by
    show B.degHom Ω C.F _ = 0; rw [map_sub, hd1, hd1, sub_self]
  obtain ⟨e, he⟩ : ∃ e : C.CurvePlace₂ → T.M, ∀ V, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V :=
    ⟨fun V => i.symm ⟨_, hmemE V⟩, fun V => by simp⟩
  have he0 : e C.inf = 0 := by
    apply i.injective; apply Subtype.ext
    rw [he, sub_self, map_zero, AddSubgroup.coe_zero]
  obtain ⟨Q, hQi, hQp, -⟩ := hAv p K k Ω hp hU C hC.1 ∅ ∅
  refine ⟨C.g + 1, fun L n A hL hA hn => ?_⟩
  have hk0 := baseFixedField_le_of_closed hU L hL
  have hPvC := hPv p K k Ω hp hU C hC.1
  have hXpt : ∀ a : Fin C.g → Fin (n * C.g + 1), ∀ W ∈ (i (∑ j, e (Q (a j))) : C.Dv).support,
      C.IsRationalPointOver L W := by
    intro a W hW
    rw [map_sum, AddSubmonoidClass.coe_finsetSum] at hW
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hW)
    rw [he] at hj
    rcases Finset.mem_union.1 (Finsupp.support_sub hj) with h1 | h1
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]
      exact RationalSupport.pt_mono ⊥ L bot_le hPvC _ hinf0
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]
      exact RationalSupport.pt_mono _ L hk0 hPvC _ (hQp _).1
  have hflX : ∀ a : Fin C.g → Fin (n * C.g + 1), T.fl (∑ j, e (Q (a j))) ≤ L := by
    intro a
    rw [hJ.2.2.2.2.2.2.1]
    exact (hJp p K k Ω hp hU C hC.1 L _ (hXpt a)).2.2 (i _).2
  have hPC0 := fun Y V => ThirdClause.thetaRestrictionThirdClause_of hJh hAv hAc p K k Ω hp hU C hC T Φ d η i L n A 0 e hJ hL
    hn hA (ExactOrderQuotient.zero_sec T L n A) he Y V
  choose Bg hBg hBgs hBgn using fun a : Fin C.g → Fin (n * C.g + 1) => hPC0 (∑ j, e (Q (a j))) C.inf
  simp only [he0, add_zero] at hBgn
  have hval : ∀ f ∈ Submodule.span L (T.Sec L n A), ∀ a : Fin C.g → Fin (n * C.g + 1),
      f (∑ j, e (Q (a j))) / T.ThetaTranslateProduct (Bg a) (∑ j, e (Q (a j))) ∈ L := by
    intro f hf a
    have h1 := SectionSpanPeriodicity.span_per L (T.Sec L n A) (∑ j, e (Q (a j))) (∑ j, e (Q (a j)))
      (T.ThetaTranslateProduct (Bg a) (∑ j, e (Q (a j)))) (T.ThetaTranslateProduct (Bg a) (∑ j, e (Q (a j))))
      (L ⊔ T.fl (∑ j, e (Q (a j)))) le_sup_left
      (fun g hg => ⟨rfl, ((hg (Bg a) (hBg a) (hBgs a)).1 _ (hBgn a)).1⟩) f hf
    exact sup_le le_rfl (hflX a) h1.2
  let ev : Submodule.span L (T.Sec L n A) →ₗ[L] ((Fin C.g → Fin (n * C.g + 1)) → L) :=
    { toFun := fun f a => ⟨(f : T.M → Ω) (∑ j, e (Q (a j))) / T.ThetaTranslateProduct (Bg a) (∑ j, e (Q (a j))),
        hval f f.2 a⟩
      map_add' := by
        intro f g; funext a; apply Subtype.ext
        simp [add_div]
      map_smul' := by
        intro c f; funext a; apply Subtype.ext
        simp [Algebra.smul_def, mul_div_assoc] }
  have hinj : Function.Injective ev := by
    refine (injective_iff_map_eq_zero ev).2 fun f hf0 => ?_
    have hz : ∀ a : Fin C.g → Fin (n * C.g + 1), (f : T.M → Ω) (∑ j, e (Q (a j))) = 0 := by
      intro a
      have h1 := congrArg Subtype.val (congrFun hf0 a)
      have h2 : (f : T.M → Ω) (∑ j, e (Q (a j))) / T.ThetaTranslateProduct (Bg a) (∑ j, e (Q (a j))) = 0 := h1
      exact (div_eq_zero_iff.1 h2).resolve_right (hBgn a)
    apply Subtype.ext
    funext X
    exact ThetaVanishing.vanish hJh hLd hJhL hGv hPv hXt hJ8L hJp hGn hAc hPc hAv hp hU C hC T Φ d η i hJ
      L n A hL hA hn e he he0 Q hQi _ f.2 hz X
  refine ⟨Module.Finite.of_injective ev hinj, ?_⟩
  calc Module.finrank L (Submodule.span L (T.Sec L n A))
      ≤ Module.finrank L ((Fin C.g → Fin (n * C.g + 1)) → L) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = (n * C.g + 1) ^ C.g := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ ≤ ((C.g + 1) * n) ^ C.g := Nat.pow_le_pow_left (by nlinarith) _

end Conclusion₃

end PadicSections.G.ThetaVarieties
