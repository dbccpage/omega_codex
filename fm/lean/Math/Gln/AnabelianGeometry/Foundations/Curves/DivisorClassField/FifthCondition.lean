import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.PrincipalInvariance
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.TranscendenceBound
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.SeventhCondition
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.RiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.PointAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem not_mem_range_algebraMap_of_isUnif_sub {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂) (t : C.F)
    (hu : B.IsUnif V (t - algebraMap Ω C.F (C.vl V t))) : t ∉ Set.range (algebraMap Ω C.F) := by
  rintro ⟨c, hc⟩
  rw [← hc, ← map_sub] at hu
  set d := c - C.vl V (algebraMap Ω C.F c)
  by_cases hd : d = 0
  · rw [hd, map_zero] at hu
    obtain ⟨b, hb⟩ : ∃ b, b ∉ V.1 := by
      by_contra h
      push_neg at h
      exact V.2.2 (eq_top_iff.2 fun x _ => h x)
    have hb0 : b ≠ 0 := fun h => hb (h ▸ V.1.zero_mem)
    have h1 : V.1.valuation b⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (by rw [← not_le, V.1.valuation_le_one_iff]; exact hb)
    have h2 := hu.2 _ h1
    rw [map_zero] at h2
    have h3 : V.1.valuation b⁻¹ = 0 := le_antisymm h2 zero_le'
    rw [Valuation.zero_iff] at h3
    exact inv_ne_zero hb0 h3
  · have h2 : V.1.valuation (algebraMap Ω C.F d⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 d⁻¹)
    have h4 : V.1.valuation (algebraMap Ω C.F d) * V.1.valuation (algebraMap Ω C.F d⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hd, map_one, map_one]
    have h5 : V.1.valuation (algebraMap Ω C.F d) * V.1.valuation (algebraMap Ω C.F d⁻¹) ≤
        V.1.valuation (algebraMap Ω C.F d) * 1 := mul_le_mul_right h2 _
    rw [h4, mul_one] at h5
    exact absurd hu.1 (not_lt.2 h5)

theorem divisorClassFieldFifthClause_of (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) : DivisorClassFieldFifthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC X hX
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  obtain ⟨y₁, hy₁, E, r, hE, hEd, hr, hXy, -⟩ := supportRationality_riemannRochSpace_holds p K k Ω hp hU C hC X hX
  choose tt htF htV htU using (hGn p K k Ω hp hU C hC).1
  set xs : Set Ω := (fun V => C.vl V (tt V)) '' (E.support : Set C.CurvePlace₂) with hxs
  set F1 := IntermediateField.adjoin K xs with hF1
  have hF0 : ∀ f ∈ C.F₀, f ∈ C.FunctionSubfieldOver ⊥ := fun f hf => by
    show _ ∈ Subfield.closure _
    exact Subfield.subset_closure (Or.inl hf)
  have hsub : ∀ V ∈ E.support, ∀ a : Ω,
      IsAlgebraic (IntermediateField.adjoin (⊥ : IntermediateField K Ω) {C.vl V (tt V)}) a →
        IsAlgebraic F1 a := by
    intro V hV a ha
    have hin : ∀ z ∈ IntermediateField.adjoin (⊥ : IntermediateField K Ω) {C.vl V (tt V)}, z ∈ F1 := by
      intro z hz
      have hz' : z ∈ (IntermediateField.adjoin (⊥ : IntermediateField K Ω) {C.vl V (tt V)}).restrictScalars K :=
        hz
      rw [IntermediateField.restrictScalars_adjoin] at hz'
      refine (IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun w hw => ?_) ?_)) hz'
      · exact (bot_le : (⊥ : IntermediateField K Ω) ≤ F1) hw
      · exact Set.singleton_subset_iff.2 (IntermediateField.subset_adjoin K xs ⟨V, hV, rfl⟩)
    let f : IntermediateField.adjoin (⊥ : IntermediateField K Ω) {C.vl V (tt V)} →+* F1 :=
      { toFun := fun z => ⟨z, hin z z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact AdjoinTranscendenceDegreeBound.alg_mono f (fun _ => rfl) (fun a b h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h') ha
  set L' : IntermediateField K Ω := (algebraicClosure F1 Ω).restrictScalars K with hL'
  have hmemL : ∀ a : Ω, IsAlgebraic F1 a → a ∈ L' := fun a ha =>
    (IntermediateField.mem_restrictScalars K).2 ((mem_algebraicClosure_iff).2 ha)
  have hPt : ∀ V ∈ E.support, C.IsRationalPointOver L' V := by
    intro V hV
    refine (hPv p K k Ω hp hU C hC L' V).2 fun f hf hfV => ?_
    have hgv := ((hGv p K k Ω hp hU C hC ⊥).2 V).2.2.2 (tt V) (hF0 _ (htF V)) (htV V)
      (not_mem_range_algebraMap_of_isUnif_sub C V (tt V) (htU V))
    have hpf : C.vl V f ∈ C.ptF ⊥ V :=
      IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hF0 f hf, hfV, rfl⟩)
    exact hmemL _ (hsub V hV _ (hgv.2 _ hpf))
  have hinf := infinityRationalBaseChange_of_coefficients laurentExpansion_Cf_holds p K k Ω hp hU C hC L'
  set D : C.Dv := E - C.nInf r with hD
  have hsupp : ∀ V ∈ D.support, C.IsRationalPointOver L' V := by
    intro V hV
    by_cases hVi : V = C.inf
    · rw [hVi]; exact hinf
    · by_cases hVE : V ∈ E.support
      · exact hPt V hVE
      · exfalso
        rw [Finsupp.mem_support_iff] at hV
        apply hV
        rw [Finsupp.notMem_support_iff] at hVE
        simp [hD, Cv.nInf, Finsupp.single_apply, Ne.symm hVi, hVE]
  have hD0 : D ∈ B.DegreeZeroDivisors Ω C.F := by
    show D.deg = 0
    rw [hD, DivisorDegreeRank.divisor_deg_sub₁₀, deg_multiple_infinity C hF, hEd, sub_self]
  have hle : C.fl X ≤ L' := by
    have h := (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC L' D hsupp).2.2 hD0
    have h' : C.fl (X + y₁) ≤ L' := by rw [hXy]; exact h
    rwa [FieldOfClassZero.divisorClassField_add_principal C hy₁ X] at h'
  have hcard : E.support.card ≤ r := by
    have h1 := DivisorDegreeRank.divisor_deg_eq_sum_coeff hF E
    rw [hEd] at h1
    have h2 : (E.support.card : ℤ) ≤ E.sum (fun _ n => n) := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun V hV => ?_
      have h0 : (0 : ℤ) ≤ E V := hE V
      have hne := Finsupp.mem_support_iff.1 hV
      simp only [Nat.cast_one]
      omega
    omega
  calc Algebra.trdeg K (C.fl X) ≤ Algebra.trdeg K F1 :=
        AdjoinTranscendenceDegreeBound.trdeg_le_of_alg F1 (C.fl X) (fun a ha =>
          (mem_algebraicClosure_iff).1 ((IntermediateField.mem_restrictScalars K).1 (hle ha)))
    _ ≤ Cardinal.mk xs := AdjoinTranscendenceDegreeBound.trdeg_adjoin_le xs
    _ ≤ Cardinal.mk (E.support : Set C.CurvePlace₂) := Cardinal.mk_image_le
    _ = E.support.card := Cardinal.mk_coe_finset
    _ ≤ C.g := by exact_mod_cast hcard.trans hr

end PadicSections.G.ThetaVarieties
