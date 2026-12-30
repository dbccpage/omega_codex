import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.AvoidanceLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorExists
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorSixthStatement_of_genericValues (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) : PlaceDivisorSixthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC 𝒟 bad
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  have hunif : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t := hbase.2.1
  have hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : C.Dv, B.IsDivOf Ω C.F f D := hbase.2.2.1
  have h0 : Module.finrank Ω (B.LSp (0 : C.Dv)) = 1 := hbase.2.2.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := hbase.2.2.2.2.2.1
  have hfd : ∀ E : C.Dv, FiniteDimensional Ω (B.LSp E) := fun E => (hg.1 E).1
  have hstep : ∀ (E : C.Dv) (V : C.CurvePlace₂), C.ℓ (E + C.pnt V) ≤ C.ℓ E + 1 :=
    fun E V => PadicSections.K.riemann_roch_one_point_step Ω C.F hF E V
  have hmono : ∀ (E : C.Dv) (V : C.CurvePlace₂), B.LSp (E - C.pnt V) ≤ B.LSp E := by
    intro E V
    refine PadicSections.K.LSp_mono_of_forall_le fun W => ?_
    simp only [Cv.pnt, Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hbp : ∀ E : C.Dv, {V : C.CurvePlace₂ | C.ℓ (E - C.pnt V) ≠ C.ℓ E - 1}.Finite := by
    intro E
    by_cases hE : C.ℓ E = 0
    · refine Set.Finite.subset Set.finite_empty fun V hV => hV ?_
      have := Submodule.finrank_mono (hmono E V)
      unfold Cv.ℓ at hE ⊢
      omega
    · have hne : B.LSp E ≠ ⊥ := fun h => hE (by unfold Cv.ℓ; rw [h, finrank_bot])
      obtain ⟨f, hfE, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨Df, hDf⟩ := hdiv f hf0
      refine Set.Finite.subset (E.support ∪ Df.support).finite_toSet fun V hV => ?_
      by_contra hno
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff,
        not_or, not_not] at hno
      apply hV
      have hfn : f ∉ B.LSp (E - C.pnt V) := by
        intro hf
        obtain ⟨t, ht⟩ := hunif V
        have h1 := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf) V t ht
        have h2 := hDf V t ht
        rw [h2, hno.2] at h1
        simp only [Cv.pnt, Finsupp.sub_apply, Finsupp.single_eq_same, hno.1] at h1
        norm_num at h1
        exact absurd (lt_of_le_of_lt h1 ht.1) (lt_irrefl _)
      have hlt : B.LSp (E - C.pnt V) < B.LSp E :=
        lt_of_le_of_ne (hmono E V) fun h => hfn (h ▸ hfE)
      have h3 := Submodule.finrank_lt_finrank_of_lt hlt
      have h4 := hstep (E - C.pnt V) V
      rw [sub_add_cancel] at h4
      change C.ℓ (E - C.pnt V) < C.ℓ E at h3
      omega
  have hk0 : IsAlgClosed (k0 K k Ω) := by
    have := hU.2.1
    have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
    exact IsAlgClosed.of_ringEquiv k _
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)).toRingEquiv
  obtain ⟨t, ht0, htc⟩ : ∃ t ∈ C.F₀, t ∉ Set.range (algebraMap Ω C.F) := by
    by_contra hno
    push Not at hno
    have hsp := hC.2.2.2.2.2.2.2.2.2.2 (C.g + 1)
    have hle : B.LSp (C.nInf ((C.g + 1 : ℕ) : ℤ)) ≤ Submodule.span Ω {(1 : C.F)} := by
      rw [hsp]
      refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨a, rfl⟩ := hno x hx.2
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_singleton one_ne_zero] at h1
    have h2 := (hg.1 (C.nInf ((C.g + 1 : ℕ) : ℤ))).2
    have hd : B.HDiv.deg (C.nInf ((C.g + 1 : ℕ) : ℤ)) = C.g + 1 := by
      simp only [Cv.nInf, Finsupp.smul_single, smul_eq_mul, mul_one]
      unfold B.HDiv.deg
      rw [Finsupp.sum_single_index (by simp), hdeg1]
      push_cast; ring
    rw [hd] at h2
    have h3 : (Module.finrank Ω (B.LSp (C.nInf ((C.g + 1 : ℕ) : ℤ))) : ℤ) ≤ 1 := by
      exact_mod_cast h1
    omega
  have hzero : ∀ c : Ω, ∃ V : C.CurvePlace₂, V.1.valuation (t - algebraMap Ω C.F c) < 1 := by
    intro c
    have hu0 : t - algebraMap Ω C.F c ∉ Set.range (algebraMap Ω C.F) := by
      rintro ⟨a, ha⟩
      exact htc ⟨a + c, by rw [map_add, ha]; ring⟩
    have hune : t - algebraMap Ω C.F c ≠ 0 := fun h => hu0 ⟨0, by rw [h, map_zero]⟩
    by_contra hno
    push Not at hno
    have hL : (t - algebraMap Ω C.F c)⁻¹ ∈ B.LSp (0 : C.Dv) := by
      refine PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 fun V s hs => ?_
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero, map_inv₀]
      exact inv_le_one_of_one_le₀ (hno V)
    have h1L : (1 : C.F) ∈ B.LSp (0 : C.Dv) := by
      refine PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 fun V s hs => ?_
      simp
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1L⟩ : B.LSp (0 : C.Dv))
      (fun h => one_ne_zero (congrArg Subtype.val h))).1 h0 ⟨_, hL⟩
    have ha' : a • (1 : C.F) = (t - algebraMap Ω C.F c)⁻¹ := congrArg Subtype.val ha
    rw [← Algebra.algebraMap_eq_smul_one] at ha'
    apply hu0
    refine ⟨a⁻¹, ?_⟩
    rw [map_inv₀, ha', inv_inv]
  have hFL : ∀ f ∈ C.F₀, f ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun f hf => Subfield.subset_closure (Or.inl hf)
  have hpt : ∀ V : C.CurvePlace₂, ∀ c ∈ k0 K k Ω, V.1.valuation (t - algebraMap Ω C.F c) < 1 →
      C.IsRationalPointOver (k0 K k Ω) V := by
    intro V c hc hV
    have htV : t ∈ V.1 := by
      have e : t = (t - algebraMap Ω C.F c) + algebraMap Ω C.F c := by ring
      rw [e]
      exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 hV.le) (V.2.1 c)
    have hng : ¬ C.IsGenericPointOver (k0 K k Ω) V := fun h =>
      h t (hFL t ht0) (fun ⟨a, _, ha⟩ => htc ⟨a, ha⟩) ⟨htV, c, hc, hV⟩
    refine (hPv p K k Ω hp hU C hC (k0 K k Ω) V).2 fun f hf hfV => ?_
    exact PadicSections.G.GreedyPointAvoidance.mem_of_alg _ _ (((hGv p K k Ω hp hU C hC (k0 K k Ω)).2 V).2.2.1 hng _
      (IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hFL f hf, hfV, rfl⟩)))
  have hvc : ∀ (V : C.CurvePlace₂) (a : Ω), a ≠ 0 → V.1.valuation (algebraMap Ω C.F a) = 1 := by
    intro V a ha
    have h1 : V.1.valuation (algebraMap Ω C.F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
    have h2 : V.1.valuation (algebraMap Ω C.F a⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
    have h3 : V.1.valuation (algebraMap Ω C.F a) * V.1.valuation (algebraMap Ω C.F a⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = _ := h3.symm
      _ ≤ V.1.valuation (algebraMap Ω C.F a) * 1 := by gcongr
      _ = _ := mul_one _
  have hG : {V : C.CurvePlace₂ | C.IsRationalPointOver (k0 K k Ω) V}.Infinite := by
    choose Vc hVc using hzero
    have hinj : Function.Injective (fun c : k0 K k Ω => Vc c) := by
      intro c c' h
      simp only at h
      by_contra hne
      have hne' : (c : Ω) - c' ≠ 0 := sub_ne_zero.2 (fun h' => hne (Subtype.ext h'))
      have h1 := hVc c
      have h2 := hVc c'
      rw [← h] at h2
      have e : algebraMap Ω C.F ((c : Ω) - c') =
          (t - algebraMap Ω C.F c') - (t - algebraMap Ω C.F c) := by rw [map_sub]; ring
      have hlt : (Vc c).1.valuation (algebraMap Ω C.F ((c : Ω) - c')) < 1 := by
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
      rw [hvc _ _ hne'] at hlt
      exact lt_irrefl _ hlt
    exact Set.infinite_of_injective_forall_mem hinj fun c => hpt _ c c.2 (hVc c)
  obtain ⟨Q, hQi, hQ⟩ := PadicSections.G.GreedyPointAvoidance.greedy _ hG
    (fun s => (bad : Set C.CurvePlace₂) ∪ ⋃ D ∈ 𝒟, {V | C.ℓ (D - ∑ x ∈ s, C.pnt x - C.pnt V) ≠
      C.ℓ (D - ∑ x ∈ s, C.pnt x) - 1})
    (fun s => (bad.finite_toSet).union (Set.Finite.biUnion (Finset.finite_toSet 𝒟) fun D _ => hbp _))
  refine ⟨Q, hQi, fun i => ⟨(hQ i).1, fun h => (hQ i).2 (Or.inl h)⟩, fun D hD j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : ∑ x ∈ (Finset.range j).image Q, C.pnt x = ∑ i ∈ Finset.range j, C.pnt (Q i) :=
      Finset.sum_image fun a _ b _ h => hQi h
    have hn := (hQ j).2
    have hn2 : ¬ (C.ℓ (D - ∑ x ∈ (Finset.range j).image Q, C.pnt x - C.pnt (Q j)) ≠
        C.ℓ (D - ∑ x ∈ (Finset.range j).image Q, C.pnt x) - 1) := fun h =>
      hn (Or.inr (Set.mem_iUnion₂.2 ⟨D, hD, h⟩))
    rw [hs, not_not] at hn2
    rw [Finset.sum_range_succ, ← sub_sub, hn2, ih]
    omega

end PadicSections.G.ThetaVarieties
