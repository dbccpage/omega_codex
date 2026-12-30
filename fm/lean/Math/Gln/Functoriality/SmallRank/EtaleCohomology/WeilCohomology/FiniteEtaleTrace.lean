import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.TraceMap
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
lemma hom_ext_generator_of_faithful_right_adjoint {C : Type*} [Category* C] {G : ModuleCat.{0} Λ ⥤ C} {H : C ⥤ ModuleCat.{0} Λ} (adj : G ⊣ H)
    [H.Faithful] {F E : C} (α β : F ⟶ E)
    (h : ∀ w : G.obj (ModuleCat.of Λ Λ) ⟶ F, w ≫ α = w ≫ β) : α = β := by
  apply H.map_injective
  ext n
  let x : ModuleCat.of Λ Λ ⟶ H.obj F := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ n)
  have e := congrArg (adj.homEquiv _ _) (h ((adj.homEquiv _ _).symm x))
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] at e
  simpa [x] using congrArg (fun z => z.hom (1 : Λ)) e
lemma hom_ext_generator_of_isEquivalence {C : Type*} [Category* C] (G : ModuleCat.{0} Λ ⥤ C) [G.IsEquivalence] {F E : C} (α β : F ⟶ E)
    (h : ∀ w : G.obj (ModuleCat.of Λ Λ) ⟶ F, w ≫ α = w ≫ β) : α = β :=
  hom_ext_generator_of_faithful_right_adjoint G.asEquivalence.toAdjunction α β h
lemma ofD0_sgl_map_comp {F G H : Sh Λ X} (a : F ⟶ G) (b : G ⟶ H) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map b)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)) (𝟙 X) 0 = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (a ≫ b)) := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map a, ofD₀_comp_ofSh, DerivedArrowOver.ofD_degreeZero_single_map, Category.assoc]
lemma point_arrow_ext_of_act {Ω : Type} [Field Ω] [IsAlgClosed Ω] {F E : Sh Λ (Sp Ω)}
    (α β : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((singleTerm₂ Λ _).obj E) ((singleTerm₂ Λ _).obj F))
    (h : ∀ w : EtaleHypercohomology ((singleTerm₂ Λ _).obj F) 0, α.act w 0 = β.act w 0) : α = β := by
  obtain ⟨α, rfl⟩ := ofD0_sgl_map_surjective α
  obtain ⟨β, rfl⟩ := ofD0_sgl_map_surjective β
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  rw [hom_ext_generator_of_isEquivalence (cst Λ (Sp Ω)) α β fun w => ?_]
  have e := h (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map w))
  rw [DerivedArrowOver.act_id_map _ _ (add_zero 0), DerivedArrowOver.act_id_map _ _ (add_zero 0), ofD0_sgl_map_comp, ofD0_sgl_map_comp] at e
  exact ofD0_sgl_map_injective e
lemma of_isTr (c : X ⟶ Y) [IsFinite c] [Etale c] {τ} (hτ : IsTr (counitArrow c (one Λ X)) τ) :
    IsTraceArrow c (ModuleCat.of Λ Λ) τ := by
  intro Ω _ _ y ι _ a h hu
  let χ : DerivedArrowOver y 0 _ _ := DerivedArrowOver.ofSh (𝟙 ((pb Λ y).obj ((push Λ c).obj (one Λ X))))
  have hχ : χ.IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
  obtain ⟨φ', hb⟩ := exists_isBC (IsPullback.of_hasPullback c y) (counitArrow c (one Λ X)) (DerivedArrowOver.u (pullback.fst c y)) χ
    (DerivedArrowOver.cst_isCartesianOfDegree _) hχ
  obtain ⟨τ', hτ'⟩ := (hχ.bij (𝟙 _) y (Category.id_comp y) 0 0 (add_zero 0) _).2 ((DerivedArrowOver.u y).comp τ y 0)
  dsimp only at hτ'
  let s : ι → {s : Sp Ω ⟶ pullback c y // s ≫ pullback.snd c y = 𝟙 _} :=
    fun j => ⟨pullback.lift (a j) (𝟙 _) (by simp [h j]), pullback.lift_snd _ _ _⟩
  have hs : ∀ j, (s j).1 ≫ pullback.fst c y = a j := fun j => pullback.lift_fst _ _ _
  have bij : Function.Bijective s := by
    constructor
    · intro j j' e
      exact (hu (a j) (h j)).unique rfl (by rw [← hs, ← hs, e])
    · intro t
      obtain ⟨j, hj, -⟩ := hu (t.1 ≫ pullback.fst c y)
        (by rw [Category.assoc, pullback.condition, ← Category.assoc, t.2, Category.id_comp])
      exact ⟨j, Subtype.ext (pullback.hom_ext ((hs j).trans hj) ((s j).2.trans t.2.symm))⟩
  have key : τ' = ∑ j, (DerivedArrowOver.u (s j).1).comp φ' (𝟙 _) 0 (s j).2 := by
    refine point_arrow_ext_of_act _ _ fun w => ?_
    rw [hτ.isWt y φ' χ hb τ' hτ' 0 w, derivedArrow_sum_act _ _ _ (add_zero 0), ← finsum_eq_sum_of_fintype]
    refine (finsum_eq_of_bijective s bij fun j => ?_).symm
    rw [one_smul, act_act_degree_zero _ _ _ (s j).2]
  refine hτ'.symm.trans ?_
  rw [key, derivedArrow_sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (s j).1 ≫ pullback.fst c y ≫ c = y := by rw [← Category.assoc, hs, h]
  rw [derivedArrow_comp_assoc_degree_zero _ _ _ (s j).2 pullback.condition.symm (Category.id_comp y), hb.w,
    ← derivedArrow_comp_assoc_degree_zero _ _ _ (hs j) rfl (h j), DerivedArrowOver.cst_comp _ (hs j)]
theorem exists_isTrSh_one (c : X ⟶ Y) [IsFinite c] [Etale c] : ∃ τ, IsTrSh c (ModuleCat.of Λ Λ) τ := by
  obtain ⟨τ, hτ, -⟩ := exists_isTr c (counitArrow_isPush c (one Λ X))
  obtain ⟨t, rfl⟩ := ofD0_sgl_map_surjective τ
  exact ⟨t, (isTrSh_iff c t).2 (of_isTr c hτ)⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
lemma isTr_trSh (c : X ⟶ Y) [IsFinite c] [Etale c] :
    IsTr (counitArrow c (one Λ X)) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (trSh c (ModuleCat.of Λ Λ)))) := by
  obtain ⟨τ, hτ, -⟩ := exists_isTr c (counitArrow_isPush c (one Λ X))
  obtain ⟨t, rfl⟩ := ofD0_sgl_map_surjective τ
  rw [(isTrSh_trSh c (exists_isTrSh_one c)).unique ((isTrSh_iff c t).2 (of_isTr c hτ))]
  exact hτ
lemma isTr_comp {c : X ⟶ Y} {P Q : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} {τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P}
    (h : IsTr φ τ) (ι : DerivedArrowOver (𝟙 Y) 0 P Q) (hι : ι.IsCartesianOfDegree) : IsTr (φ.comp ι c 0) (τ.comp ι (𝟙 Y) 0) := by
  intro T X' g g' c' P' φ' χ hb I _ a ha hu τ' hτ' n w
  obtain ⟨χ₀, rfl⟩ := (hι.bij g g (Category.comp_id g) 0 0 (add_zero 0) _).2 χ
  refine h φ' χ₀ ⟨hb.sq, hb.c₁, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hb.c₂ hι, ?_⟩ I a ha hu τ' ?_ n w
  · apply (hι.bij (g' ≫ c) (g' ≫ c) (Category.comp_id _) 0 0 (add_zero 0) _).1
    exact ((derivedArrow_comp_assoc_degree_zero _ _ _ hb.sq.w.symm (Category.comp_id g) (Category.comp_id _)).trans hb.w).trans
      (derivedArrow_comp_assoc_degree_zero _ _ _ rfl (Category.comp_id c) (Category.comp_id _)).symm
  · apply (hι.bij g g (Category.comp_id _) 0 0 (add_zero 0) _).1
    exact ((derivedArrow_comp_assoc_degree_zero _ _ _ (Category.id_comp g) (Category.comp_id g) (Category.comp_id _)).trans hτ').trans
      (derivedArrow_comp_assoc_degree_zero _ _ _ (Category.comp_id g) (Category.id_comp _) (Category.comp_id _)).symm
theorem extCohomologyEquiv_tr₂ (c : X ⟶ Y) [IsFinite c] [Etale c] {Q : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) Q} (hφ : φ.IsPush)
    {τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) Q} (hτ : IsTr φ τ) (i : ℕ) (x : ConstantSheafCohomology X (ModuleCat.of Λ Λ) i) (w : EtaleHypercohomology Q i)
    (hw : φ.act w i = extCohomologyEquiv X _ i x) : extCohomologyEquiv Y _ i (ConstantSheafCohomology.tr c _ i x) = τ.act w i := by
  obtain ⟨ι, rfl⟩ := (counitArrow_isPush c (one Λ X) 0 0 (add_zero 0) _).2 φ
  have hι : ι.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).1 (DerivedArrowOver.IsPush.of_comp _ _ hφ (counitArrow_isPush c _))
  rw [(exists_isTr c hφ).unique hτ (isTr_comp (isTr_trSh c) ι hι),
    extCohomologyEquiv_tr c i x (ι.act w i) ((act_act_degree_zero _ _ _ (Category.comp_id c)).trans hw)]
  exact act_act_degree_zero _ _ _ (Category.id_comp _)
end EtaleCohomologyTheory
end
end
