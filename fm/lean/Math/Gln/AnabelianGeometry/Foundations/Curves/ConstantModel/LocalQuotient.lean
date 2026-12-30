import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.GenusZero

noncomputable section

open Classical

namespace PadicSections.G.GenusLocalBaseChange

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.GeneratedSubfieldModel PadicSections.G.GenusZeroRationality

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem g1P : G1P := by
  intro p k Ω _ _ _ hp hU C hC J hJg hJd K₁ _ _ _ _ _ hbot
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := PadicSections.G.AlgebraicDescentFunctionField.ffP p k Ω hp hU C hC J hJg hJd K₁ hbot
  have hT := PadicSections.G.PerfectUniversalDomain.topP p k Ω hp hU C hC J hJg hJd K₁ hbot
  obtain ⟨⟨g, hg⟩, -⟩ := PadicSections.V.CBaseT_base K₁ (Phi K₁ C J) hF
  refine ⟨g, ?_, hg⟩
  by_contra hg0
  have hg0' : g = 0 := by omega
  subst hg0'
  have hg00 : B.IsGenus K₁ (Phi K₁ C J) 0 := by simpa using hg
  obtain ⟨x, htr, htop⟩ := exists_transcendental_generator_of_genus_zero hF hg00
  set x' : C.F := (x : C.F) with hx'
  have htop' : IntermediateField.adjoin Ω ({x'} : Set C.F) = ⊤ := by
    have hΦle : ∀ z ∈ Phi K₁ C J, z ∈ IntermediateField.adjoin Ω ({x'} : Set C.F) := by
      intro z hz
      have h1 : z ∈ (IntermediateField.adjoin K₁ ({x} : Set (Phi K₁ C J))).map (Phi K₁ C J).val := by
        rw [htop]
        exact ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩
      rw [IntermediateField.adjoin_map] at h1
      have h2 : IntermediateField.adjoin K₁ ((Phi K₁ C J).val '' ({x} : Set (Phi K₁ C J))) ≤
          (IntermediateField.adjoin Ω ({x'} : Set C.F)).restrictScalars K₁ := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨w, hw, rfl⟩
        rw [Set.mem_singleton_iff.1 hw]
        exact IntermediateField.mem_adjoin_simple_self Ω x'
      exact h2 h1
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Ω C.F) ∪ (Phi K₁ C J : Set C.F)) := by
      rw [hT]
      exact Subfield.mem_top z
    refine (Subfield.closure_le.2 ?_ : _ ≤ (IntermediateField.adjoin Ω ({x'} : Set C.F)).toSubfield) hz
    rintro w (⟨c, rfl⟩ | hw)
    · exact (IntermediateField.adjoin Ω ({x'} : Set C.F)).algebraMap_mem c
    · exact hΦle w hw
  have hxr : x' ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨c, hc⟩
    have hli : LinearIndependent K₁ ![(1 : Phi K₁ C J), x] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · subst ht
        simp at hst
        exact ⟨hst, rfl⟩
      · exfalso
        apply htr
        have : x = algebraMap K₁ (Phi K₁ C J) (-(s / t)) := by
          rw [Algebra.algebraMap_eq_smul_one]
          have h2 : t • x = -(s • (1 : Phi K₁ C J)) := eq_neg_of_add_eq_zero_right hst
          calc x = t⁻¹ • (t • x) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = _ := by rw [h2, smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
        rw [this]
        exact isAlgebraic_algebraMap _
    have hΩ := PadicSections.G.PerfectUniversalDomain.frP p k Ω hp hU C hC J hJg hJd K₁ hbot 2 _ hli
    have hΩ' : LinearIndependent Ω ![(1 : C.F), x'] := by
      convert hΩ using 1
      ext i
      fin_cases i <;> simp [hx']
    rw [LinearIndependent.pair_iff] at hΩ'
    have := (hΩ' c (-1) (by rw [Algebra.smul_def, mul_one, neg_one_smul, hc, add_neg_cancel])).2
    exact one_ne_zero (neg_eq_zero.1 this)
  have htr' : Transcendental Ω x' := fun halg => hxr (hC.1.2.2 x' halg)
  have hx0 : x' ≠ 0 := fun h => hxr ⟨0, by rw [h, map_zero]⟩
  have hxi : x'⁻¹ ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨c, hc⟩
    exact hxr ⟨c⁻¹, by rw [map_inv₀, hc, inv_inv]⟩
  have htri : Transcendental Ω x'⁻¹ := fun halg => hxi (hC.1.2.2 _ halg)
  have htopi : IntermediateField.adjoin Ω ({x'⁻¹} : Set C.F) = ⊤ := by
    rw [eq_top_iff, ← htop', IntermediateField.adjoin_simple_le_iff]
    have h := inv_mem (IntermediateField.mem_adjoin_simple_self Ω x'⁻¹)
    rwa [inv_inv] at h
  obtain ⟨-, hunif, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω C.F hC.1
  obtain ⟨⟨D', hD'⟩, hP⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds Ω C.F hC.1 x' htr'
  have hDi : B.IsDivOf Ω C.F x'⁻¹ (-D') := by
    intro V t ht
    rw [map_inv₀, hD' V t ht, Finsupp.neg_apply, zpow_neg]
  have hd1 : B.HDiv.deg (PadicSections.O.DivisorPolePart₂ D') = 1 := by
    rw [← (hP D' hD').2, IntermediateField.finrank_eq_one_iff_eq_top.2 htop']
    rfl
  have hd2 : B.HDiv.deg (PadicSections.O.DivisorPolePart₂ (-D')) = 1 := by
    rw [← ((PadicSections.K.poleDegreeEqFieldDegree_holds Ω C.F hC.1 _ htri).2 _ hDi).2,
      IntermediateField.finrank_eq_one_iff_eq_top.2 htopi]
    rfl
  have hp0 : ∀ E : B.HDiv Ω C.F, ∀ V, 0 ≤ PadicSections.O.DivisorPolePart₂ E V := fun E V => by
    rw [pole_apply]; exact le_max_right _ _
  obtain ⟨W, hW⟩ := single_of_deg_one _ (hp0 D') hdeg1 hd1
  obtain ⟨V, hV⟩ := single_of_deg_one _ (hp0 (-D')) hdeg1 hd2
  have hDdec : D' = C.pnt V - C.pnt W := by
    ext U
    have h1 := congrArg (fun E : B.HDiv Ω C.F => E U) hV
    have h2 := congrArg (fun E : B.HDiv Ω C.F => E U) hW
    simp only [pole_apply, Finsupp.neg_apply, neg_neg] at h1 h2
    unfold Cv.pnt
    rw [Finsupp.sub_apply, ← h1, ← h2]
    omega
  have hprin : C.pnt V - C.pnt W ∈ B.Prin Ω C.F := ⟨x', hx0, hDdec ▸ hD'⟩
  have hVW := (PadicSections.G.ThetaVarieties.gn_holds₃ p k k Ω hp hU C hC).2.2.1 V W hprin
  subst hVW
  rw [sub_self] at hDdec
  rw [hDdec] at hW
  have h3 := congrArg (fun E : B.HDiv Ω C.F => E V) hW
  simp [pole_apply] at h3

theorem regularFunctionLocalQuotient_holds : PadicSections.G.LocalBaseChange₂.RegularFunctionLocalQuotient :=
  PadicSections.G.GeneratedSubfieldModel.localQuotient_of_subfieldModelExistence PadicSections.G.PerfectUniversalDomain.umP PadicSections.G.AlgebraicDescentFunctionField.ffP g1P PadicSections.G.PerfectUniversalDomain.frP
    PadicSections.G.PerfectUniversalDomain.topP

end PadicSections.G.GenusLocalBaseChange
