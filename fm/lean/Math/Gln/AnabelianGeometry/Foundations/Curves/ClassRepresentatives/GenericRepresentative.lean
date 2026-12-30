import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.TupleSupport
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.IndependentValues
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.GaloisInvariance
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.Pencil

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂ DivisorDegreeRank

theorem Jg_of_clauses (hJ5 : J5) (hPc : GaloisActionFirstClause) (hAc : PlaceDivisorThirdStatement) (hRa : PlaceDivisorFifthStatement) (hJ6 : J6) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement)
    (hRationalPointOfUniformizer : RationalPointOfUniformizer) (hXt : PlaceDivisorEleventhStatement) (hJ8 : J8) (hJR : CurveWithFormFifthStatement) (hJ8L : J8L) (hAv : PlaceDivisorSixthStatement) : PlaceDivisorFifteenthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 L L' L'' P X hCl' hLL' hgen hsep hLL'' hPj hX hfl
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC0.1
  have hPD := principal_le_degreeZero₂ (Ω := Ω) (F := C.F) hF
  obtain ⟨y₀, hy₀, hsuppX', hOvr⟩ :=
    exists_principal_add_rational_support hJ5 hPc hAc hRa hp hU C hC0 L L' X hCl' hLL' hX hfl
  set X' := X + y₀ with hX'def
  have hX'0 : X' ∈ B.DegreeZeroDivisors Ω C.F := add_mem hX (hPD hy₀)
  have hG := hGv p K k Ω hp hU C hC0
  have hanti : ∀ {M N : IntermediateField K Ω} {V : C.CurvePlace₂}, M ≤ N → C.IsGenericPointOver N V → C.IsGenericPointOver M V := by
    intro M N V hMN hN
    rw [((hG M).2 V).1]
    intro f hf
    exact ((hG N).2 V).1.mp hN f (FL_monotone C hMN hf)
  have hPt : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), C.ptF ⊥ V ≤ M → C.IsRationalPointOver M V := by
    intro M V hM
    rw [hPv p K k Ω hp hU C hC0 M V]
    intro f hf hfV
    apply hM
    have hf' : f ∈ C.FunctionSubfieldOver ⊥ := Subfield.subset_closure (Or.inl hf)
    exact IntermediateField.subset_adjoin K
      (((⊥ : IntermediateField K Ω) : Set Ω) ∪ {b | ∃ g ∈ C.FunctionSubfieldOver ⊥, g ∈ V.1 ∧ b = C.vl V g})
      (Or.inr ⟨f, hf', hfV, rfl⟩)
  obtain ⟨G, hGc, hGpt, -⟩ := hRa p K k Ω hp hU C hC0 L''
  have hX'G : X' ∈ G := (hGc X').2 fun N => ovr_mono₂ C hLL'' (hOvr N)
  have hEPG : C.PlaceSumDivisor₂ P ∈ G := by
    unfold Cv.PlaceSumDivisor₂
    exact sum_mem fun j _ => hGpt (P j) (hPj j)
  have hAOvr : C.IsSpannedOverSubfield L'' (B.LSp (X' + C.PlaceSumDivisor₂ P)) := by
    have := (hGc _).1 (add_mem hX'G hEPG) 0
    simpa [Cv.nInf] using this
  have hn : ∀ N : ℤ, (C.nInf N).deg = N := by
    intro N
    unfold Cv.nInf
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_eq_coeff hF]
  have hEPdeg : ∀ R : Fin C.g → C.CurvePlace₂, (C.PlaceSumDivisor₂ R).deg = C.g := by
    intro R
    unfold Cv.PlaceSumDivisor₂
    change B.degHom Ω C.F (∑ j, Finsupp.single (R j) (1 : ℤ)) = _
    rw [map_sum (B.degHom Ω C.F)]
    simp only [show ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 from
      fun V => divisor_deg_single_eq_coeff hF V 1]
    simp
  have hZ0 : C.PlaceSumDivisor₂ P - C.nInf C.g ∈ B.DegreeZeroDivisors Ω C.F := by
    change B.HDiv.deg _ = 0
    rw [divisor_deg_sub₁₀, hEPdeg, hn, sub_self]
  have hY0 : X' + (C.PlaceSumDivisor₂ P - C.nInf C.g) ∈ B.DegreeZeroDivisors Ω C.F := add_mem hX'0 hZ0
  have h6 := hJ6 p K k Ω hp hU C hC0 L' hCl'
  have hGenZ : C.Gen L' (C.PlaceSumDivisor₂ P - C.nInf C.g) :=
    (h6.2.1 _ hZ0).2 ⟨P, hgen, by rw [sub_self]; exact zero_mem _⟩
  have hflX' : C.fl X' ≤ L' := by
    have := ((hJ5 p K k Ω hp hU C hC0 L' X X hX hX).2.1 y₀ hy₀).1
    rw [hX'def, this]; exact hfl.trans hLL'
  have hfl0 : C.fl 0 = ⊥ := ((hJ5 p K k Ω hp hU C hC0 L' X X hX hX).2.1 0 (zero_mem _)).2
  have hneg0 : -X' ∈ B.DegreeZeroDivisors Ω C.F := neg_mem hX'0
  have hflneg : C.fl (-X') ≤ C.fl X' := by
    have := (hJ5 p K k Ω hp hU C hC0 L' 0 X' (zero_mem _) hX'0).2.2.2.2.2.1
    rw [zero_sub, hfl0, bot_sup_eq] at this
    exact this
  have h1 : C.fl (X' + (C.PlaceSumDivisor₂ P - C.nInf C.g)) ≤ C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) ⊔ C.fl X' := by
    have := (hJ5 p K k Ω hp hU C hC0 L' _ (-X') hZ0 hneg0).2.2.2.2.2.1
    rw [sub_neg_eq_add, add_comm] at this
    exact this.trans (sup_le_sup_left hflneg _)
  have h2 : C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) ≤ C.fl (X' + (C.PlaceSumDivisor₂ P - C.nInf C.g)) ⊔ C.fl X' := by
    have := (hJ5 p K k Ω hp hU C hC0 L' _ X' hY0 hX'0).2.2.2.2.2.1
    rwa [add_sub_cancel_left] at this
  have hStepUValuesGeneric : C.Gen L' (X' + (C.PlaceSumDivisor₂ P - C.nInf C.g)) := by
    unfold Cv.Gen at hGenZ ⊢
    rw [le_antisymm (adjoin_le_adjoin_of_le_sup₃ hflX' h1) (adjoin_le_adjoin_of_le_sup₃ hflX' h2)]
    exact hGenZ
  obtain ⟨Q, hQgen, hQ⟩ := (h6.2.1 _ hY0).1 hStepUValuesGeneric
  have hDh : C.PlaceSumDivisor₂ Q - (X' + C.PlaceSumDivisor₂ P) ∈ B.Prin Ω C.F := by
    have e : C.PlaceSumDivisor₂ Q - (X' + C.PlaceSumDivisor₂ P) = -(X' + (C.PlaceSumDivisor₂ P - C.nInf C.g) - (C.PlaceSumDivisor₂ Q - C.nInf C.g)) := by
      abel
    rw [e]; exact neg_mem hQ
  obtain ⟨h₀, hh₀, hdiv₀⟩ := hDh
  have hpointDivisorNonneg : 0 ≤ C.PlaceSumDivisor₂ Q := by
    unfold Cv.PlaceSumDivisor₂
    exact Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 zero_le_one
  have hell : C.ℓ (X' + C.PlaceSumDivisor₂ P) = 1 := by
    have e1 := ell_tupleDivisor_eq_one_of_generic hXt hJ8 hJR hJ8L hAv hp hU C hC0 L' hCl' Q hQgen
    have hPr : X' + C.PlaceSumDivisor₂ P - C.PlaceSumDivisor₂ Q ∈ B.Prin Ω C.F := by
      have e : X' + C.PlaceSumDivisor₂ P - C.PlaceSumDivisor₂ Q = -(C.PlaceSumDivisor₂ Q - (X' + C.PlaceSumDivisor₂ P)) := by abel
      rw [e]; exact neg_mem ⟨h₀, hh₀, hdiv₀⟩
    have e2 := PadicSections.G.finrank_LSp_add_of_mem_prin (A := C.PlaceSumDivisor₂ Q) hPr
    rw [add_sub_cancel] at e2
    unfold Cv.ℓ at e1 ⊢
    rw [e2, e1]
  have hh₀mem : h₀ ∈ B.LSp (X' + C.PlaceSumDivisor₂ P) := by
    refine mem_of_eff hdiv₀ ?_
    rw [sub_add_cancel]; exact hpointDivisorNonneg
  have hspan : B.LSp (X' + C.PlaceSumDivisor₂ P) = Submodule.span Ω {h₀} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨h₀, hh₀mem⟩ : B.LSp (X' + C.PlaceSumDivisor₂ P))
        (fun h => hh₀ (congrArg Subtype.val h))).1 hell ⟨w, hw⟩
      have : c • h₀ = w := congrArg Subtype.val hc
      rw [← this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self h₀)
    · rw [Submodule.span_le]; simpa using hh₀mem
  obtain ⟨h, ⟨hhL, hhF⟩, hh0⟩ : ∃ h ∈ (B.LSp (X' + C.PlaceSumDivisor₂ P) : Set C.F) ∩ (C.FunctionSubfieldOver L'' : Set C.F), h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : (B.LSp (X' + C.PlaceSumDivisor₂ P) : Set C.F) ∩ (C.FunctionSubfieldOver L'' : Set C.F) ⊆ {0} := fun x hx => hcon x hx
    have hbot : B.LSp (X' + C.PlaceSumDivisor₂ P) = ⊥ := by
      unfold Cv.IsSpannedOverSubfield at hAOvr
      rw [hAOvr]
      exact (Submodule.span_le.2 (hsub.trans (by simp))).antisymm bot_le |>.trans (by simp)
    apply hh₀
    have := hh₀mem
    rw [hbot] at this
    exact (Submodule.mem_bot Ω).1 this
  rw [SetLike.mem_coe, hspan, Submodule.mem_span_singleton] at hhL
  obtain ⟨c, rfl⟩ := hhL
  have hc0 : c ≠ 0 := by rintro rfl; exact hh0 (zero_smul Ω h₀)
  have hdiv : B.IsDivOf Ω C.F (c • h₀) (C.PlaceSumDivisor₂ Q - (X' + C.PlaceSumDivisor₂ P)) := by
    intro V t ht
    rw [Algebra.smul_def, map_mul, hdiv₀ V t ht]
    have h1 : V.1.valuation (algebraMap Ω C.F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    have h2 : V.1.valuation (algebraMap Ω C.F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hne : V.1.valuation (algebraMap Ω C.F c) ≠ 0 := by simp [hc0]
    have h3 : V.1.valuation (algebraMap Ω C.F c) = 1 :=
      le_antisymm h1 (by rwa [inv_le_one₀ (zero_lt_iff.2 hne)] at h2)
    rw [h3, one_mul]
  have hQgp : ∀ j, C.IsGenericPointOver L' (Q j) := fun j => hanti le_sup_left (hQgen j)
  have hQinj : Function.Injective Q := by
    intro i j hij
    by_contra hne
    have hpt : C.IsRationalPointOver (L' ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L' (Q i')) (Q i) := by
      apply hPt
      refine (pointField_mono₃ C (bot_le : (⊥ : IntermediateField K Ω) ≤ L') (Q i)).trans ?_
      exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le hne le_rfl))
    rw [hij] at hpt
    exact not_pt C (hQgen j) hpt
  have hQX' : ∀ j, X' (Q j) = 0 := by
    intro j
    by_contra hne
    exact not_pt C (hQgp j) (hsuppX' (Q j) (Finsupp.mem_support_iff.2 hne))
  have hQpt : ∀ j, C.IsRationalPointOver L'' (Q j) := by
    intro j
    by_cases hPQ : ∃ i, P i = Q j
    · obtain ⟨i, hi⟩ := hPQ
      rw [← hi]; exact hPj i
    · push Not at hPQ
      have hcoef : (C.PlaceSumDivisor₂ Q - (X' + C.PlaceSumDivisor₂ P)) (Q j) = 1 := by
        rw [Finsupp.sub_apply, Finsupp.add_apply, EP_apply_self_of_injective C Q hQinj j, hQX' j,
          EP_apply_eq_zero_of_ne C P (Q j) hPQ]
        simp
      obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 (Q j)
      have hv := hdiv (Q j) t ht
      rw [hcoef, zpow_one] at hv
      have hunif : B.IsUnif (Q j) (c • h₀) := ⟨by rw [hv]; exact ht.1, fun a ha => by rw [hv]; exact ht.2 a ha⟩
      exact hRationalPointOfUniformizer p K k Ω hp hU C hC0 L'' (c • h₀) (Q j) hsep hhF hunif
  refine ⟨y₀ + (C.PlaceSumDivisor₂ Q - (X' + C.PlaceSumDivisor₂ P)), add_mem hy₀ ⟨h₀, hh₀, hdiv₀⟩, ?_⟩
  have e : X + (y₀ + (C.PlaceSumDivisor₂ Q - (X' + C.PlaceSumDivisor₂ P))) = C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P := by
    rw [hX'def]; abel
  rw [e]
  intro V hV
  rcases Finset.mem_union.1 (Finsupp.support_sub hV) with hV' | hV'
  · obtain ⟨j, rfl⟩ := exists_eq_of_mem_support_EP C Q V hV'
    exact hQpt j
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_support_EP C P V hV'
    exact hPj i

end PadicSections.G.ThetaVarieties
