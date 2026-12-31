import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.BaseExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.ExtendingAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.SpanBaseChange

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ConstantFieldDescentStatement PadicSections.G.ExtendingAutomorphisms PadicSections.G.FixedClosureSpanImage

theorem functionFieldBecomesCurve_of_descent (hD : GxD) : FunctionFieldBecomesCurve := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU Fk _ _ F₀ g hF hg hg1 hKf
  haveI : IsAlgClosure K k := hU.2.1
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨K'k, hfin, hDK⟩ := hD p K k hp hU.1 hU.2.1 Fk F₀ g hF hg hg1 hKf
  let ι : k →ₐ[K] Ω := IsScalarTower.toAlgHom K k Ω
  refine ⟨K'k.map ι, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, -, rfl⟩ := (IntermediateField.mem_map _).1 hx
    exact AlgHom.mem_fieldRange.2 ⟨c, rfl⟩
  · exact LinearEquiv.finiteDimensional (IntermediateField.equivMap K'k ι).toLinearEquiv
  intro K'' hK hK' hfin''
  let Kk : IntermediateField K k := K''.comap ι
  have hK'Kk : K'k ≤ Kk := fun c hc => hK' ((IntermediateField.mem_map _).2 ⟨c, hc, rfl⟩)
  have hfinKk : FiniteDimensional K Kk := by
    let f : Kk →ₗ[K] K'' :=
      { toFun := fun c => ⟨ι c, c.2⟩
        map_add' := fun a b => by ext; simp
        map_smul' := fun r a => by ext; simp }
    exact Module.Finite.of_injective f (fun a b h => Subtype.ext (ι.toRingHom.injective
      (congrArg Subtype.val h)))
  obtain ⟨hlin, v₀, κ₀, hdeg, hrank, hrat, hLN⟩ := hDK Kk hK'Kk hfinKk
  obtain ⟨F, _, _, _, _, _, _, hli, htop, hlift⟩ := cons2 k Ω Fk
  have hc : ∀ c : k, algebraMap Ω F (algebraMap k Ω c) = algebraMap Fk F (algebraMap k Fk c) := by
    intro c; rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  obtain ⟨x, hx, hFF, -, -⟩ := constantExtension_isFunField_finrank_eq hc hli htop hF
  have hM : UltralimitFunctionField.IsModel k Ω Fk F := ⟨hk, hΩ, hF, hFF, htop, x, GenBCConsA.transc_map hli hx⟩
  obtain ⟨hex, hcases⟩ := place_extension_of_linearDisjoint hli hM
  choose e he using fun y => (hex y).exists
  have hC2 := finrank_and_genus_eq_of_constant_extension (k1 := k) (KK := Ω) (F1 := Fk) (F := F) hM e he
  have hLSp : ∀ D : HDiv k Fk, LSp (Finsupp.mapDomain e D) =
      Submodule.span Ω (algebraMap Fk F '' (LSp D : Set Fk)) := fun D =>
    le_antisymm (riemannRochSpace_mapDomain_le_span hM e he D) (span_image_le_riemannRochSpace_mapDomain hM e he D)
  choose sK hsK using hKf.2.2
  have hlift' : ∀ σ : Ω ≃ₐ[K''] Ω, ∃ τ : F ≃+* F,
      (∀ a : Ω, τ (algebraMap Ω F a) = algebraMap Ω F (σ a)) ∧
      ∀ f : Fk, τ (algebraMap Fk F f) =
        algebraMap Fk F ((sK ((σ.restrictScalars K).restrictNormal k)).σ f) := by
    intro σ
    refine hlift ((σ.restrictScalars K).restrictNormal k).toRingEquiv σ.toRingEquiv
      (sK ((σ.restrictScalars K).restrictNormal k)).σ (fun c => ?_)
      (fun c => (hsK _).2 c)
    exact (AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) k c).symm
  choose τ hτΩ hτF using hlift'
  let lift : (Ω ≃ₐ[K''] Ω) → ConstantPreservingAut₃ Ω F := fun σ =>
    ⟨τ σ, fun c => ⟨σ c, hτΩ σ c⟩, fun c => ⟨σ.symm c, by
      rw [RingEquiv.symm_apply_eq, hτΩ, AlgEquiv.apply_symm_apply]⟩⟩
  let j : Fk →+* F := algebraMap Fk F
  let C : Cv K'' Ω := Cv.mk F (Subfield.closure (Set.range (algebraMap K'' F) ∪ j '' (F₀ : Set Fk)))
    g (e v₀) (Finsupp.mapDomain e κ₀) lift
  have hF₀ : ∀ f : F, f ∈ C.F₀ ↔ ∃ a ∈ fK Kk F₀, j a = f := by
    have h1 : C.F₀ ≤ (fK Kk F₀).map j := by
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨a, rfl⟩
        obtain ⟨c, hca⟩ := AlgHom.mem_fieldRange.1 (hK a.2)
        have hcK : c ∈ Kk := by
          show ι c ∈ K''
          rw [hca]; exact a.2
        refine Subfield.mem_map.2 ⟨algebraMap k Fk c, Subfield.subset_closure (Or.inl ⟨c, hcK, rfl⟩), ?_⟩
        show algebraMap Fk F (algebraMap k Fk c) = algebraMap Ω F (a : Ω)
        rw [← hc]; exact congrArg (algebraMap Ω F) hca
      · rintro _ ⟨f, hf, rfl⟩
        exact Subfield.mem_map.2 ⟨f, Subfield.subset_closure (Or.inr hf), rfl⟩
    have h2 : (fK Kk F₀).map j ≤ C.F₀ := by
      refine Subfield.map_le_iff_le_comap.2 (Subfield.closure_le.2 (Set.union_subset ?_ ?_))
      · rintro _ ⟨c, hcK, rfl⟩
        refine Subfield.subset_closure (Or.inl ⟨⟨ι c, hcK⟩, ?_⟩)
        show algebraMap Ω F (algebraMap k Ω c) = algebraMap Fk F (algebraMap k Fk c)
        exact hc c
      · intro f hf
        exact Subfield.subset_closure (Or.inr ⟨f, hf, rfl⟩)
    intro f
    constructor
    · intro hf; exact Subfield.mem_map.1 (h1 hf)
    · intro hf; exact h2 (Subfield.mem_map.2 hf)
  have hFLb : C.FunctionSubfieldOver ⊥ = C.F₀ := by
    apply le_antisymm
    · refine Subfield.closure_le.2 (Set.union_subset (fun _ h => h) ?_)
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
      exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
    · exact fun z hz => Subfield.subset_closure (Or.inl hz)
  have hFLk : C.FunctionSubfieldOver (IntermediateField.extendScalars hK) = j.fieldRange := by
    apply le_antisymm
    · refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · intro f hf
        obtain ⟨a, -, rfl⟩ := (hF₀ f).1 hf
        exact RingHom.mem_fieldRange.2 ⟨a, rfl⟩
      · rintro _ ⟨a, ha, rfl⟩
        obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 ((IntermediateField.mem_extendScalars hK).1 ha)
        refine RingHom.mem_fieldRange.2 ⟨algebraMap k Fk c, ?_⟩
        exact (hc c).symm
    · rintro _ ⟨y, rfl⟩
      have hle : Subfield.closure (Set.range (algebraMap k Fk) ∪ (F₀ : Set Fk)) ≤
          (C.FunctionSubfieldOver (IntermediateField.extendScalars hK)).comap j := by
        refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
        · rintro _ ⟨c, rfl⟩
          show j (algebraMap k Fk c) ∈ C.FunctionSubfieldOver (IntermediateField.extendScalars hK)
          rw [show j (algebraMap k Fk c) = algebraMap Ω F (algebraMap k Ω c) from (hc c).symm]
          exact Subfield.subset_closure (Or.inr ⟨algebraMap k Ω c,
            (IntermediateField.mem_extendScalars hK).2 (AlgHom.mem_fieldRange.2 ⟨c, rfl⟩), rfl⟩)
        · intro f hf
          exact Subfield.subset_closure (Or.inl ((hF₀ _).2 ⟨f, Subfield.subset_closure (Or.inr hf), rfl⟩))
      have hy : y ∈ Subfield.closure (Set.range (algebraMap k Fk) ∪ (F₀ : Set Fk)) := by
        rw [hKf.2.1]; trivial
      exact hle hy
  have hPt0 : ∀ v, (v = v₀ ∨ v ∈ κ₀.support) → C.IsRationalPointOver ⊥ (e v) := by
    intro v hv
    obtain ⟨⟨t, ht, hu⟩, hres⟩ := hrat v hv
    refine ⟨⟨j t, by rw [hFLb]; exact (hF₀ _).2 ⟨t, ht, rfl⟩,
      isUnif_algebraMap hF htop v (e v) (he v) hu⟩, ?_⟩
    intro f hf hfV
    rw [hFLb] at hf
    obtain ⟨a, ha, rfl⟩ := (hF₀ f).1 hf
    have ha' : a ∈ v.1 := by rw [← he v]; exact hfV
    obtain ⟨c, hcK, hc'⟩ := hres a ha ha'
    refine ⟨algebraMap k Ω c, IntermediateField.mem_bot.2 ⟨⟨ι c, hcK⟩, rfl⟩, ?_⟩
    rw [hc, ← map_sub]
    exact valuation_algebraMap_lt_one v (e v) (he v) hc'
  have hdeg' : ∀ D : HDiv k Fk, HDiv.deg (Finsupp.mapDomain e D) = D.deg :=
    deg_mapDomain_of_deg_eq_one e (PadicSections.V.CBaseT_base k Fk hF).2.2.2.2.2.1 (PadicSections.V.CBaseT_base Ω F hFF).2.2.2.2.2.1
  have hsub : ∀ D : HDiv k Fk, j '' ((LSp D : Set Fk) ∩ fK Kk F₀) ⊆
      (LSp (Finsupp.mapDomain e D) : Set F) ∩ C.F₀ := by
    rintro D _ ⟨f, ⟨hf, hf'⟩, rfl⟩
    refine ⟨?_, (hF₀ _).2 ⟨f, hf', rfl⟩⟩
    rw [hLSp]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  have hLI : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ C.F₀) → LinearIndependent K'' x →
      LinearIndependent Ω x := by
    intro n x hx hxli
    choose y hy hyx using fun i => (hF₀ (x i)).1 (hx i)
    have hxy : x = fun i => algebraMap Fk F (y i) := funext fun i => (hyx i).symm
    subst hxy
    refine hli (Fin n) y ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc0
    by_contra hne
    have hne' : c ≠ 0 := fun h => hne (fun i => by rw [h]; rfl)
    obtain ⟨c', hc'K, hc'0, hc'sum⟩ := hlin n y c hy hne' hc0
    rw [Fintype.linearIndependent_iff] at hxli
    have hsum : ∑ i, (⟨ι (c' i), hc'K i⟩ : K'') • algebraMap Fk F (y i) = 0 := by
      have : ∑ i, (⟨ι (c' i), hc'K i⟩ : K'') • algebraMap Fk F (y i) =
          algebraMap Fk F (∑ i, c' i • y i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact hc (c' i)
      rw [this, hc'sum, map_zero]
    have h0 := hxli _ hsum
    apply hc'0
    funext i
    have h1 : ι (c' i) = 0 := congrArg Subtype.val (h0 i)
    exact ι.toRingHom.injective (h1.trans (map_zero ι).symm)
  have hPtk : ∀ V : C.CurvePlace₂, C.IsRationalPointOver (IntermediateField.extendScalars hK) V ↔ V ∈ Set.range e := by
    intro V
    constructor
    · rintro ⟨⟨t, ht, hu⟩, -⟩
      rw [hFLk] at ht
      obtain ⟨s, rfl⟩ := RingHom.mem_fieldRange.1 ht
      rcases hcases V with hoff | ⟨y, hy⟩
      · exfalso
        have hs0 : s ≠ 0 := by
          rintro rfl
          exact B.Voc_unif_ne_zero V hu (by simp)
        have h1 : V.1.valuation (algebraMap Fk F s) = 1 :=
          valuation_eq_one_of_mem_of_inv_mem₄ V.1 ((map_ne_zero _).2 hs0) (hoff s) (by rw [← map_inv₀]; exact hoff s⁻¹)
        have := hu.1
        rw [h1] at this
        exact lt_irrefl _ this
      · exact ⟨y, (hex y).unique (he y) hy⟩
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base k Fk hF).2.1 y
        exact ⟨j π, by rw [hFLk]; exact RingHom.mem_fieldRange.2 ⟨π, rfl⟩,
          isUnif_algebraMap hF htop y (e y) (he y) hπ⟩
      · intro f hf hfV
        rw [hFLk] at hf
        obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hf
        have ha : a ∈ y.1 := by rw [← he y]; exact hfV
        obtain ⟨c, hc'⟩ := PadicSections.V.CPDeg1_value hF y ha
        refine ⟨algebraMap k Ω c, (IntermediateField.mem_extendScalars hK).2
          (AlgHom.mem_fieldRange.2 ⟨c, rfl⟩), ?_⟩
        rw [hc, ← map_sub]
        exact valuation_algebraMap_lt_one y (e y) (he y) hc'
  refine ⟨C, j, e, ⟨⟨hFF, (hC2.2 g).1 hg, hg1, fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩),
    ?_, hLI, ?_, hPt0 v₀ (Or.inl rfl), ?_, ?_, ?_⟩, ?_⟩, rfl, ?_⟩
  · rw [eq_top_iff]
    intro z _
    have hz : z ∈ (IntermediateField.adjoin Ω (Set.range (algebraMap Fk F))).toSubfield := by
      rw [htop]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hz
    refine Subfield.closure_le.2 ?_ hz
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨a, IntermediateField.mem_top, rfl⟩)
    · have hb : j b ∈ C.FunctionSubfieldOver (IntermediateField.extendScalars hK) := by
        rw [hFLk]; exact RingHom.mem_fieldRange.2 ⟨b, rfl⟩
      exact Subfield.closure_mono (Set.union_subset_union_right _
        (Set.image_mono (fun _ _ => IntermediateField.mem_top))) hb
  · intro σ
    refine ⟨hτΩ σ, fun f hf => fix_closure (τ σ) _ ?_ f hf⟩
    rintro _ (⟨a, rfl⟩ | ⟨f, hf, rfl⟩)
    · show τ σ (algebraMap Ω F (algebraMap K'' Ω a)) = algebraMap Ω F (algebraMap K'' Ω a)
      rw [hτΩ, AlgEquiv.commutes]
    · show τ σ (algebraMap Fk F f) = algebraMap Fk F f
      rw [hτF, (hsK _).1 f hf]
  · intro V hV
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hV)
    exact hPt0 v (Or.inr hv)
  · show HDiv.deg (Finsupp.mapDomain e κ₀) = _
    rw [hdeg', hdeg]
  · intro N
    have hm : C.nInf N = Finsupp.mapDomain e ((N : ℤ) • Finsupp.single v₀ 1) := by
      rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]; rfl
    rw [hm]
    apply le_antisymm
    · conv_lhs => rw [hLSp, hLN N]
      refine Submodule.span_le.2 fun z hz => Submodule.span_mono (hsub _) (span_image _ hz)
    · exact Submodule.span_le.2 Set.inter_subset_left
  · show Module.finrank Ω (LSp (2 • Finsupp.mapDomain e κ₀)) = g
    haveI : FiniteDimensional k (LSp (2 • κ₀)) := Module.finite_of_finrank_pos (by omega)
    rw [← Finsupp.mapDomain_smul]
    exact ((hC2.1 _ this).2).trans hrank
  · refine ⟨fun c => (hc c).symm, rfl, hFLk, fun v V => ?_, hPtk,
      fun v t ht => isUnif_algebraMap hF htop v (e v) (he v) ht, hLSp⟩
    constructor
    · rintro rfl; exact he v
    · intro h; exact (hex v).unique h (he v)

end PadicSections.G.ZarhinThetaJacobians
