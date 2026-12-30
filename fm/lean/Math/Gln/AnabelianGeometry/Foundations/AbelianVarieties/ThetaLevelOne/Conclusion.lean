import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.CoefficientRelation

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Conclusion₂

open Clauses₂ ThetaSectionDivisor

theorem main (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) (hJhL : JhL) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L)
    (hJp : RationalSpanStatement) (hGn : PlaceDivisorTowerClause) (hAc : PlaceDivisorThirdStatement) (hPc : GaloisActionFirstClause) (hAv : PlaceDivisorSixthStatement) (hUq : PlaceDivisorEighthStatement) : JacobianTenthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT L A f hL hA hf
  obtain ⟨Φ, d, η, i, hJ0⟩ := hT
  have hJ : C.IsJacobianData (k0 K k Ω) T Φ d η i := hJ0
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, -, -, -, -, -, -, -, hκ0, hκd, -⟩ := hC.1
  have hd1 : ∀ W : C.CurvePlace₂, B.degHom Ω C.F (C.pnt W) = 1 :=
    Cv.deg_single_one_of_place_deg_one₂ (fun W => PadicSections.V.CPDeg1_main Ω C.F hF W)
  have hA0 : B.degHom Ω C.F (i A : C.Dv) = 0 := (i A).2
  have hmemE : ∀ V : C.CurvePlace₂, C.pnt C.inf - C.pnt V ∈ B.DegreeZeroDivisors Ω C.F := fun V => by
    show B.degHom Ω C.F _ = 0; rw [map_sub, hd1, hd1, sub_self]
  obtain ⟨e, he⟩ : ∃ e : C.CurvePlace₂ → T.M, ∀ V, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V :=
    ⟨fun V => i.symm ⟨_, hmemE V⟩, fun V => by simp⟩
  have hRr : ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h, Cv.IsLeadingCoeffRepresentative Φ (dd C T i η A f) Z h := by
    intro Z hZ
    have hmY : Z - C.κ - (i A : C.Dv) - C.pnt C.inf ∈ B.DegreeZeroDivisors Ω C.F := by
      change B.degHom Ω C.F (Z - C.κ - (i A : C.Dv) - C.pnt C.inf) = 0
      rw [map_sub, map_sub, map_sub, hd1, hA0]
      change Z.deg - C.κ.deg - 0 - 1 = 0
      rw [hZ, hκd]; ring
    obtain ⟨Y, hY⟩ : ∃ Y : T.M, (i Y : C.Dv) = Z - C.κ - (i A : C.Dv) - C.pnt C.inf :=
      ⟨i.symm ⟨_, hmY⟩, by simp⟩
    have hZY : zZ C T i 1 A Y = Z := by unfold zZ; rw [one_smul, hY]; abel
    rw [← hZY]
    exact UniformizerValuationRelation.exists_coefficient_relation_theta_level_one hJh hLd hJhL hGv hPv hXt hJ8L hJp hGn hAc hPc hAv hp hU C hC T Φ d η i
      L A f e hJ hL hA hf he Y
  have hU2 := hUq p K k Ω hp hU C hC.1 Φ d hJ.2.1 (dd C T i η A f) hRr
  obtain ⟨hd0, -, -⟩ := hJh p K k Ω hp hU C hC.1 Φ d hJ.2.1
  refine ⟨dd C T i η A f Φ.D₀, ?_, fun X => ?_⟩
  · have hD0 : Φ.D₀ - C.κ - (i A : C.Dv) ∈ B.DegreeZeroDivisors Ω C.F := by
      change B.degHom Ω C.F (Φ.D₀ - C.κ - (i A : C.Dv)) = 0
      rw [map_sub, map_sub, hA0]
      change Φ.D₀.deg - C.κ.deg - 0 = 0
      rw [Φ.hdeg, hκd]; ring
    obtain ⟨X0, hX0⟩ : ∃ X : T.M, (i X : C.Dv) = Φ.D₀ - C.κ - (i A : C.Dv) := ⟨i.symm ⟨_, hD0⟩, by simp⟩
    have hDX0 : C.κ + (i X0 : C.Dv) + (i A : C.Dv) = Φ.D₀ := by rw [hX0]; abel
    have ha := dd_translate_eq_div C T i η A f X0
    rw [hDX0] at ha
    have hθ : T.ϑ (X0 + A) = ((Additive.toMul (η (i X0 + i A)) : Ωˣ) : Ω) := by
      rw [hJ.2.2.2.1, map_add, AddSubgroup.coe_add, ← add_assoc, hDX0, hd0, mul_one]
    have hθ0 : T.ϑ (X0 + A) ≠ 0 := by rw [hθ]; exact Units.ne_zero _
    have hRg := hf A hA ![A, A] (fun j => by fin_cases j <;> simpa using hA) (by simp [Fin.sum_univ_two])
    have hDn0 : T.ThetaTranslateProduct ![A, A] X0 = T.ϑ (X0 + A) * T.ϑ (X0 + A) := by
      simp [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two]
    have hmem := (hRg.1 X0 (by rw [hDn0]; exact mul_ne_zero hθ0 hθ0)).1
    simp only at hmem
    rw [hDn0] at hmem
    have hval : f X0 * T.ϑ (X0 + A) / (T.ϑ (X0 + A) * T.ϑ (X0 + A)) = dd C T i η A f Φ.D₀ := by
      rw [ha, ← hθ]; field_simp
    rw [hval, hJ.2.2.2.2.2.2.1] at hmem
    have hk0 := baseFixedField_le_of_closed hU L hL
    have hPvC := hPv p K k Ω hp hU C hC.1
    have hApt : ∀ W ∈ (i A : C.Dv).support, C.IsRationalPointOver L W := by
      refine RationalSupport.supp_pt L (fun V => hPc p K k Ω hp hU C hC.1 L V hL) _ ?_
      intro σ hσ
      rw [← hJ.2.2.2.2.2.1 σ A, hA σ hσ]
    have hsupp : ∀ W ∈ (i X0 : C.Dv).support, C.IsRationalPointOver L W := by
      intro W hW
      rw [hX0] at hW
      rcases Finset.mem_union.1 (Finsupp.support_sub hW) with h1 | h1
      · rcases Finset.mem_union.1 (Finsupp.support_sub h1) with h2 | h2
        · exact RationalSupport.pt_mono _ L hk0 hPvC W (hJ.1.1 W h2)
        · exact RationalSupport.pt_mono ⊥ L bot_le hPvC W (hκ0 W h2)
      · exact hApt W h1
    have hfl := (hJp p K k Ω hp hU C hC.1 L _ hsupp).2.2 (i X0).2
    exact sup_le le_rfl hfl hmem
  · have hD : (C.κ + (i X : C.Dv) + (i A : C.Dv)).deg = (C.g : ℤ) - 1 := by
      change B.degHom Ω C.F (C.κ + (i X : C.Dv) + (i A : C.Dv)) = _
      rw [map_add, map_add, hA0, show B.degHom Ω C.F (i X : C.Dv) = 0 from (i X).2]
      change C.κ.deg + 0 + 0 = _
      rw [hκd]; ring
    have h1 := hU2 _ hD
    rw [dd_translate_eq_div] at h1
    have hη : ((Additive.toMul (η (i X + i A)) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    rw [hJ.2.2.2.1 (X + A), map_add, AddSubgroup.coe_add, ← add_assoc, mul_left_comm, ← h1]
    field_simp

end Conclusion₂

end PadicSections.G.ThetaVarieties
