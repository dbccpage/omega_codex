import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.GenericClassOfTuple

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_generic_tuple_of_generic_class (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) (hJ5 : J5) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement) {p : ℕ}
    {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (X : C.Dv) (hX : X ∈ B.DegreeZeroDivisors Ω C.F)
    (hG : C.Gen L X) :
    ∃ P, C.IsIndependentGenericPoints L P ∧ X - (C.PlaceSumDivisor₂ P - C.nInf C.g) ∈ B.Prin Ω C.F := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F (C.g : ℤ) := hC.2.1
  have hg1 : 1 ≤ C.g := hC.2.2.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  have hdeg : ∀ V : B.HPlace Ω C.F, V.deg = 1 := hbase.2.2.2.2.2.1
  have hunif : ∀ V : C.CurvePlace₂, ∃ t : C.F, B.IsUnif V t := hbase.2.1
  have hdg : ∀ D : C.Dv, D.deg = B.degHom Ω C.F D := fun _ => rfl
  have hd1 : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 := fun V => by
    show B.HDiv.deg _ = 1
    rw [PadicSections.G.RiemannRochInterpolation.deg_single, hdeg]
    simp
  have hdEP : ∀ R : Fin C.g → C.CurvePlace₂, (C.PlaceSumDivisor₂ R).deg = C.g := by
    intro R
    rw [hdg]
    unfold Cv.PlaceSumDivisor₂
    rw [map_sum]
    simp [hd1]
  have hdN : (C.nInf C.g).deg = C.g := by
    rw [hdg]
    unfold Cv.nInf
    rw [map_zsmul, hd1]
    simp
  have hX0 : X.deg = 0 := hX
  obtain ⟨Kc, hKd, hRR⟩ := PadicSections.G.RiemannRochInterpolation.canon hF hg
  have hℓ : 1 ≤ Module.finrank Ω (B.LSp (X + C.nInf C.g)) := by
    have h1 := hRR (X + C.nInf C.g)
    rw [hdg, map_add, ← hdg, ← hdg, hX0, hdN] at h1
    omega
  obtain ⟨f, hfL, hf0⟩ : ∃ f, B.InL (X + C.nInf C.g) f ∧ f ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : B.LSp (X + C.nInf C.g) = ⊥ := by
      unfold B.LSp
      rw [Submodule.span_eq_bot]
      exact h
    rw [hbot, finrank_bot] at hℓ
    omega
  obtain ⟨Df, hDf⟩ := hbase.2.2.1 f hf0
  have hDf0 : Df.deg = 0 := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions Ω C.F hF Df
    ⟨f, hf0, hDf⟩
  have hE : ∀ V, 0 ≤ (X + C.nInf C.g + Df) V := fun V => by
    have := PadicSections.V.add_nonneg_of_inL_of_isDivOf₂ hunif hfL hDf V
    simpa [Finsupp.add_apply] using this
  have hEs : (X + C.nInf C.g + Df).sum (fun _ m => m) = C.g := by
    have h1 : (X + C.nInf C.g + Df).deg = C.g := by
      rw [hdg, map_add, map_add, ← hdg, ← hdg, ← hdg, hX0, hdN, hDf0]
      ring
    have h2 : (X + C.nInf C.g + Df).sum (fun _ m => m) = (X + C.nInf C.g + Df).deg := by
      unfold B.HDiv.deg
      exact Finsupp.sum_congr fun V _ => by simp [hdeg V]
    rw [h2, h1]
  obtain ⟨Q, hQ⟩ := exists_sum_single_eq_of_nonneg C.g _ hE hEs
  have hEQ : C.PlaceSumDivisor₂ Q = X + C.nInf C.g + Df := hQ
  have hpr : X - (C.PlaceSumDivisor₂ Q - C.nInf C.g) ∈ B.Prin Ω C.F := by
    have e : X - (C.PlaceSumDivisor₂ Q - C.nInf C.g) = -Df := by rw [hEQ]; abel
    rw [e]
    exact (B.Prin Ω C.F).neg_mem ⟨f, hf0, hDf⟩
  refine ⟨Q, ?_, hpr⟩
  choose tt htt0 httV httn using fun V => exists_regular_nonconstant_mem_baseFunctionField hGn hp hU C hC V
  have httL : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), tt V ∈ C.FunctionSubfieldOver M :=
    fun M V => Subfield.subset_closure (Or.inl (htt0 V))
  have hGvt := fun (M : IntermediateField K Ω) (V : C.CurvePlace₂) =>
    ((hGv p K k Ω hp hU C hC M).2 V).2.2.2 (tt V) (httL M V) (httV V) (httn V)
  have hD'0 : C.PlaceSumDivisor₂ Q - C.nInf C.g ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F (C.PlaceSumDivisor₂ Q - C.nInf C.g) = 0
    rw [map_sub, ← hdg, ← hdg, hdEP, hdN, sub_self]
  have hJ5D := hJ5 p K k Ω hp hU C hC L _ _ hD'0 hD'0
  have hfl : C.fl X = C.fl (C.PlaceSumDivisor₂ Q - C.nInf C.g) := by
    have h := (hJ5D.2.1 _ hpr).1
    rwa [add_sub_cancel] at h
  have hinf0 : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  have hptM : ∀ i, C.ptF L (Q i) ≤ L ⊔ ⨆ i : Fin C.g, C.ptF L (Q i) := fun i =>
    (le_iSup (fun i => C.ptF L (Q i)) i).trans le_sup_right
  have hPtM : ∀ V ∈ (C.PlaceSumDivisor₂ Q - C.nInf C.g).support, C.IsRationalPointOver (L ⊔ ⨆ i : Fin C.g, C.ptF L (Q i)) V := by
    intro V hV
    refine (hPv p K k Ω hp hU C hC _ V).2 fun f hf hfV => ?_
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
    · obtain ⟨i, rfl⟩ := exists_eq_of_tupleDivisor_pos C Q V (lt_of_le_of_ne (EP_apply_nonneg C Q V)
        (Ne.symm (Finsupp.mem_support_iff.1 h)))
      exact hptM i (placeValue_mem_ptF C L (Q i) f (Subfield.subset_closure (Or.inl hf)) hfV)
    · have hs : (C.nInf C.g).support ⊆ {C.inf} := by
        unfold Cv.nInf
        exact (Finsupp.support_smul).trans Finsupp.support_single_subset
      have hVi : V = C.inf := Finset.mem_singleton.1 (hs h)
      subst hVi
      exact (bot_le (a := L ⊔ ⨆ i : Fin C.g, C.ptF L (Q i)))
        ((hPv p K k Ω hp hU C hC ⊥ C.inf).1 hinf0 f hf hfV)
  have hflM := (hJp p K k Ω hp hU C hC _ _ hPtM).2.2 hD'0
  have hLM : L ≤ L ⊔ ⨆ i : Fin C.g, C.ptF L (Q i) := le_sup_left
  have hge : (C.g : Cardinal) ≤ Algebra.trdeg L (IntermediateField.extendScalars hLM) := by
    have hle : IntermediateField.adjoin L (C.fl X : Set Ω) ≤ IntermediateField.extendScalars hLM := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [hfl] at hy
      exact hflM hy
    have := PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono hle
    rw [hG] at this
    exact this
  intro j
  by_contra hnot
  let N := IntermediateField.adjoin L ((fun i => C.vl (Q i) (tt (Q i))) '' {j}ᶜ)
  let Y : IntermediateField K Ω := ((algebraicClosure N Ω).restrictScalars L).restrictScalars K
  have hLY : L ≤ Y := fun c hc => by
    show c ∈ algebraicClosure N Ω
    rw [mem_algebraicClosure_iff]
    have hcN : c ∈ N := N.algebraMap_mem (⟨c, hc⟩ : L)
    exact isAlgebraic_algebraMap (⟨c, hcN⟩ : N)
  have hPY : ∀ i, i ≠ j → C.ptF L (Q i) ≤ Y := fun i hi b hb => by
    show b ∈ algebraicClosure N Ω
    rw [mem_algebraicClosure_iff]
    refine PadicSections.G.TranscendenceDegreeOfClosure.alg_mono (IntermediateField.adjoin.mono L _ _ ?_) ((hGvt L (Q i)).2 b hb)
    rintro _ rfl
    exact ⟨i, hi, rfl⟩
  have hMjY : L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (Q i) ≤ Y :=
    sup_le hLY (iSup₂_le fun i hi => hPY i hi)
  have hPjY : C.ptF L (Q j) ≤ Y := fun b hb => by
    have hmono : C.ptF L (Q j) ≤ C.ptF (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (Q i)) (Q j) := by
      unfold Cv.ptF
      refine IntermediateField.adjoin.mono K _ _ ?_
      rintro a (ha | ⟨f, hf, hfV, rfl⟩)
      · exact Or.inl (le_sup_left (a := L) ha)
      · exact Or.inr ⟨f, FL_le_FL_of_le₂ C le_sup_left hf, hfV, rfl⟩
    have h1 := ((hGv p K k Ω hp hU C hC _).2 (Q j)).2.2.1 hnot b (hmono hb)
    show b ∈ algebraicClosure N Ω
    rw [mem_algebraicClosure_iff]
    by_contra h2
    exact transcendental_of_forall_isAlgebraic N _ (fun x hx => by
      have := hMjY hx
      exact (mem_algebraicClosure_iff).1 this) h2 h1
  have hMY : L ⊔ ⨆ i : Fin C.g, C.ptF L (Q i) ≤ Y := by
    refine sup_le hLY (iSup_le fun i => ?_)
    by_cases hij : i = j
    · rw [hij]; exact hPjY
    · exact hPY i hij
  have h1 : Algebra.trdeg L (IntermediateField.extendScalars hLM) ≤
      Algebra.trdeg L ((algebraicClosure N Ω).restrictScalars L) :=
    PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono (fun x hx => hMY hx)
  rw [PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq] at h1
  have h2 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_adjoin_le (K := L) ((fun i => C.vl (Q i) (tt (Q i))) '' {j}ᶜ)
  have h3 := Cardinal.mk_image_le (f := fun i => C.vl (Q i) (tt (Q i))) (s := ({j}ᶜ : Set (Fin C.g)))
  have hc : ({j}ᶜ : Set (Fin C.g)) = ↑(Finset.univ.erase j) := by ext; simp
  have hcard : Cardinal.mk ↥({j}ᶜ : Set (Fin C.g)) = ((C.g - 1 : ℕ) : Cardinal) := by
    rw [hc, Finset.coe_sort_coe, Cardinal.mk_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have h4 := hge.trans (h1.trans (h2.trans (h3.trans hcard.le)))
  have h5 : C.g ≤ C.g - 1 := by exact_mod_cast h4
  omega

end PadicSections.G.ThetaVarieties
