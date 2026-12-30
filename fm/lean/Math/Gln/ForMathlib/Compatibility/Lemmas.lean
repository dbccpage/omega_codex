module

public import Mathlib
public import Gln.ForMathlib.Compatibility.ShortNames

public section

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.overlappingInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

instance CompatibilityTheory.TrivSqZeroExt.isScalarTower_self {S R M : Type*} [Mul R] [AddZeroClass M]
    [SMul R M] [SMul Rᵐᵒᵖ M] [SMul S R] [DistribSMul S M] [IsScalarTower S R R]
    [IsScalarTower S R M] [SMulCommClass S Rᵐᵒᵖ M] :
    IsScalarTower S (TrivSqZeroExt R M) (TrivSqZeroExt R M) where
  smul_assoc s x y := TrivSqZeroExt.ext (smul_assoc s x.fst y.fst) <| by
    change (s • x.fst) • y.snd + MulOpposite.op y.fst • s • x.snd =
      s • (x.fst • y.snd + MulOpposite.op y.fst • x.snd)
    rw [smul_add, smul_assoc, smul_comm s (MulOpposite.op y.fst)]

instance CompatibilityTheory.TrivSqZeroExt.smulCommClass_self {S R M : Type*} [Mul R] [AddZeroClass M]
    [SMul R M] [SMul Rᵐᵒᵖ M] [SMul S R] [DistribSMul S M] [SMulCommClass R S R]
    [SMulCommClass R S M] [IsScalarTower S Rᵐᵒᵖ M] :
    SMulCommClass (TrivSqZeroExt R M) S (TrivSqZeroExt R M) where
  smul_comm x s y := TrivSqZeroExt.ext (smul_comm x.fst s y.fst) <| by
    change x.fst • s • y.snd + MulOpposite.op (s • y.fst) • x.snd =
      s • (x.fst • y.snd + MulOpposite.op y.fst • x.snd)
    rw [smul_add, smul_comm x.fst s, MulOpposite.op_smul, smul_assoc]

@[expose, reducible] noncomputable def CompatibilityTheory.MeasureTheory.ProbabilityMeasure.map
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : MeasureTheory.ProbabilityMeasure Ω) {f : Ω → Ω'}
    (f_aemble : AEMeasurable f (ν : MeasureTheory.Measure Ω)) :
    MeasureTheory.ProbabilityMeasure Ω' :=
  _root_.MeasureTheory.ProbabilityMeasure.map ν f

theorem CompatibilityTheory.List.findIdx_cons.{u_1} {α : Type u_1} {p : α → Bool} {b : α} {l : List α} : List.findIdx p (b :: l) = bif p b then (0 : ℕ) else List.findIdx p l + (1 : ℕ) := by
  intros; simpa using _root_.List.findIdx_cons ..

theorem CompatibilityTheory.Finset.one_le_prod.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f : ι → R} {s : Finset ι} (hf : ∀ i ∈ s, (1 : R) ≤ f i) : (1 : R) ≤ ∏ i ∈ s, f i := by
  apply _root_.Finset.one_le_prod₀ <;> assumption

theorem CompatibilityTheory.MvPolynomial.ringKrullDim_of_isNoetherianRing.{u_1, u_2} {R : Type u_1} [CommRing R] [IsNoetherianRing R] {ι : Type u_2} [Finite ι] : ringKrullDim (MvPolynomial ι R) = ringKrullDim R + (↑(Nat.card ι) : WithBot ℕ∞) := by
  intros; simpa using _root_.MvPolynomial.ringKrullDim_of_isNoetherianRing ..

protected theorem CompatibilityTheory.MeasurableSet.cond.{u_1} {α : Type u_1} {m : MeasurableSpace α} {s₁ s₂ : Set α} (h₁ : MeasurableSet s₁) (h₂ : MeasurableSet s₂) {i : Bool} : MeasurableSet (bif i then s₁ else s₂) := by
  intros; simp_all [_root_.MeasurableSet.cond]

theorem CompatibilityTheory.MeasureTheory.MemLp.integral_indicator_norm_ge_le.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f : α → β} (hf : MeasureTheory.MemLp f (1 : ENNReal) μ) (hmeas : MeasureTheory.StronglyMeasurable f) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (M : ℝ), ∫⁻ (x : α), (↑‖Set.indicator {x : α | M ≤ (↑‖f x‖₊ : ℝ)} f x‖₊ : ENNReal) ∂μ ≤ ENNReal.ofReal ε := by
  intros; apply _root_.MeasureTheory.MemLp.integral_indicator_norm_ge_le <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.MemLp.eLpNorm_indicator_norm_ge_le.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {p : ENNReal} {f : α → β} (hf : MeasureTheory.MemLp f p μ) (hmeas : MeasureTheory.StronglyMeasurable f) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (M : ℝ), MeasureTheory.eLpNorm (Set.indicator {x : α | M ≤ (↑‖f x‖₊ : ℝ)} f) p μ ≤ ENNReal.ofReal ε := by
  intros; apply _root_.MeasureTheory.MemLp.eLpNorm_indicator_norm_ge_le <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.UniformIntegrable.spec.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {p : ENNReal} {f : ι → α → β} (hp : p ≠ (0 : ENNReal)) (hp' : p ≠ ⊤) (hfu : MeasureTheory.UniformIntegrable f p μ) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (C : NNReal), ∀ (i : ι), MeasureTheory.eLpNorm (Set.indicator {x : α | C ≤ ‖f i x‖₊} (f i)) p μ ≤ ENNReal.ofReal ε := by
  intros; apply _root_.MeasureTheory.UniformIntegrable.spec <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.List.map_filter_eq_foldr.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → β} {p : α → Bool} {as : List α} : List.map f (List.filter p as) = List.foldr (fun (a : α) (bs : List β) => bif p a then f a :: bs else bs) [] as := by
  intros; simpa using _root_.List.map_filter_eq_foldr ..

theorem CompatibilityTheory.NonUnitalAlgHom.map_adjoin.{u, v, w, u_1} {F : Type u_1} (R : Type u) (A : Type v) {B : Type w} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocSemiring B] [Module R B] [FunLike F A B] [NonUnitalAlgHomClass F R A B] [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B] (f : F) (s : Set A) : NonUnitalSubalgebra.map f (NonUnitalAlgebra.adjoin R s) = NonUnitalAlgebra.adjoin R ((⇑f : A → B) '' s) := by
  apply _root_.NonUnitalAlgHom.map_adjoin <;> assumption

theorem CompatibilityTheory.CategoryTheory.Limits.colimitIsoSwapCompColim_hom_app.{v₁, v₂, u₁, u₂, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] [CategoryTheory.Limits.HasColimitsOfShape J C] (G : CategoryTheory.Functor J (CategoryTheory.Functor K C)) (X : K) : CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom (CategoryTheory.Limits.colimitIsoSwapCompColim G)) X = CategoryTheory.CategoryStruct.comp (CategoryTheory.Iso.hom (CategoryTheory.Limits.colimitObjIsoColimitCompEvaluation G X)) (CategoryTheory.Limits.colimMap (CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom (CategoryTheory.Functor.flipIsoCurrySwapUncurry G)) X)) := by
  intros; ext; simp_all

theorem CompatibilityTheory.CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.ι_isoColimit_inv_assoc.{v_1, u_1, v_2, u_2, v_4, u_4} {C : Type u_1} {D : Type u_2} {H : Type u_4} [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Category.{v_2, u_2} D] [CategoryTheory.Category.{v_4, u_4} H] {L : CategoryTheory.Functor C D} {F : CategoryTheory.Functor C H} {E : CategoryTheory.Functor.LeftExtension L F} {Y : D} (h : CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt E Y) [CategoryTheory.Limits.HasColimit (CategoryTheory.Functor.comp (CategoryTheory.CostructuredArrow.proj L Y) F)] (g : CategoryTheory.CostructuredArrow L Y) {Z : H} (h__ : CategoryTheory.Functor.obj (CategoryTheory.StructuredArrow.right E) Y ⟶ Z) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.ι (CategoryTheory.Functor.comp (CategoryTheory.CostructuredArrow.proj L Y) F) g) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Iso.inv (CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.isoColimit h)) h__) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (CategoryTheory.NatTrans.app (CategoryTheory.StructuredArrow.hom E) (CategoryTheory.CostructuredArrow.left g)) (CategoryTheory.Functor.map (CategoryTheory.StructuredArrow.right E) (CategoryTheory.CostructuredArrow.hom g))) h__ := by
  intros; simpa using _root_.CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.ι_isoColimit_inv_assoc ..

theorem CompatibilityTheory.SkewMonoidAlgebra.sum_single.{u_1, u_2} {k : Type u_1} {G : Type u_2} [AddCommMonoid k] (f : SkewMonoidAlgebra k G) : SkewMonoidAlgebra.sum f SkewMonoidAlgebra.single = f := by
  apply _root_.SkewMonoidAlgebra.sum_single <;> assumption

theorem CompatibilityTheory.List.idxOf_cons.{u_1} {α : Type u_1} {x : α} {xs : List α} {y : α} [BEq α] : List.idxOf y (x :: xs) = bif x == y then (0 : ℕ) else List.idxOf y xs + (1 : ℕ) := by
  intros; simpa using _root_.List.idxOf_cons ..

theorem CompatibilityTheory.Finset.comp_inf'_eq_inf'_comp.{u_2, u_3, u_4} {α : Type u_2} {β : Type u_3} {γ : Type u_4} [SemilatticeSup α] [SemilatticeSup γ] {s : Finset β} (H : Finset.Nonempty s) {f : β → α} (g : α → γ) (g_sup : ∀ (x y : α), g (x ⊔ y) = g x ⊔ g y) : g (Finset.sup' s H f) = Finset.sup' s H (g ∘ f) := by
  apply _root_.Finset.apply_sup'_eq_sup'_comp <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_indicator_const'.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {c : ε} {s : Set α} (hs : MeasurableSet s) (hμs : (μ : Set α → ENNReal) s ≠ (0 : ENNReal)) (hp : p ≠ (0 : ENNReal)) : MeasureTheory.eLpNorm (Set.indicator s fun (x : α) => c) p μ = ‖c‖ₑ * (μ : Set α → ENNReal) s ^ ((1 : ℝ) / ENNReal.toReal p) := by
  intros; apply _root_.MeasureTheory.eLpNorm_indicator_const' <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} [PseudoEMetricSpace β] {μ : MeasureTheory.Measure α} [SemilatticeSup ι] [Nonempty ι] [Countable ι] {f : ι → α → β} {g : α → β} {s : Set α} (hf : ∀ (n : ι), Measurable fun (a : α) => EDist.edist (f n a) (g a)) (hsm : MeasurableSet s) (hs : (μ : Set α → ENNReal) s ≠ ⊤) (hfg : ∀ᵐ (x : α) ∂μ, x ∈ s → Filter.Tendsto (fun (n : ι) => f n x) Filter.atTop (nhds (g x))) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ t ⊆ s, MeasurableSet t ∧ (μ : Set α → ENNReal) t ≤ ENNReal.ofReal ε ∧ TendstoUniformlyOn f g Filter.atTop (s \ t) := by
  intros; apply _root_.MeasureTheory.tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.tendstoUniformlyOn_of_ae_tendsto.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} [PseudoEMetricSpace β] {μ : MeasureTheory.Measure α} [SemilatticeSup ι] [Nonempty ι] [Countable ι] {f : ι → α → β} {g : α → β} {s : Set α} (hf : ∀ (n : ι), MeasureTheory.StronglyMeasurable (f n)) (hg : MeasureTheory.StronglyMeasurable g) (hsm : MeasurableSet s) (hs : (μ : Set α → ENNReal) s ≠ ⊤) (hfg : ∀ᵐ (x : α) ∂μ, x ∈ s → Filter.Tendsto (fun (n : ι) => f n x) Filter.atTop (nhds (g x))) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ t ⊆ s, MeasurableSet t ∧ (μ : Set α → ENNReal) t ≤ ENNReal.ofReal ε ∧ TendstoUniformlyOn f g Filter.atTop (s \ t) := by
  intros; apply _root_.MeasureTheory.tendstoUniformlyOn_of_ae_tendsto <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.MemLp.integral_indicator_norm_ge_nonneg_le.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f : α → β} (hf : MeasureTheory.MemLp f (1 : ENNReal) μ) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (M : ℝ), (0 : ℝ) ≤ M ∧ ∫⁻ (x : α), ‖Set.indicator {x : α | M ≤ (↑‖f x‖₊ : ℝ)} f x‖ₑ ∂μ ≤ ENNReal.ofReal ε := by
  intros; apply _root_.MeasureTheory.MemLp.integral_indicator_norm_ge_nonneg_le <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.NonUnitalAlgHom.injective_codRestrict.{u, v, v', w} {F : Type v'} {R : Type u} {A : Type v} {B : Type w} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocSemiring B] [Module R B] [FunLike F A B] [NonUnitalAlgHomClass F R A B] (f : F) (S : NonUnitalSubalgebra R B) (hf : ∀ (x : A), (f : A → B) x ∈ S) : Function.Injective (⇑(NonUnitalAlgHom.codRestrict f S hf) : A → ↥S) ↔ Function.Injective (⇑f : A → B) := by
  apply _root_.NonUnitalAlgHom.injective_codRestrict <;> assumption

theorem CompatibilityTheory.CategoryTheory.Limits.colimit.pre_eq.{v₁, u₁, v₂, u₂, v, u} {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] {C : Type u} [CategoryTheory.Category.{v, u} C] {F : CategoryTheory.Functor J C} [CategoryTheory.Limits.HasColimit F] {E : CategoryTheory.Functor K J} [CategoryTheory.Limits.HasColimit (CategoryTheory.Functor.comp E F)] (s : CategoryTheory.Limits.ColimitCocone (CategoryTheory.Functor.comp E F)) (t : CategoryTheory.Limits.ColimitCocone F) : CategoryTheory.Limits.colimit.pre F E = CategoryTheory.CategoryStruct.comp (CategoryTheory.Iso.hom (CategoryTheory.Limits.colimit.isoColimitCocone s)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.IsColimit.desc (CategoryTheory.Limits.ColimitCocone.isColimit s) (CategoryTheory.Limits.Cocone.whisker E (CategoryTheory.Limits.ColimitCocone.cocone t))) (CategoryTheory.Iso.inv (CategoryTheory.Limits.colimit.isoColimitCocone t))) := by
  intros; simpa using _root_.CategoryTheory.Limits.colimit.pre_eq ..

theorem CompatibilityTheory.CategoryTheory.Limits.HasColimit.isoOfEquivalence_inv_π.{v₁, u₁, v₂, u₂, v, u} {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] {C : Type u} [CategoryTheory.Category.{v, u} C] {F : CategoryTheory.Functor J C} [CategoryTheory.Limits.HasColimit F] {G : CategoryTheory.Functor K C} [CategoryTheory.Limits.HasColimit G] (e : J ≌ K) (w : CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) G ≅ F) (k : K) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.ι G k) (CategoryTheory.Iso.inv (CategoryTheory.Limits.HasColimit.isoOfEquivalence e w)) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map G (CategoryTheory.NatTrans.app (CategoryTheory.Equivalence.counitInv e) k)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom w) (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.inverse e) k)) (CategoryTheory.Limits.colimit.ι F (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.inverse e) k))) := by
  intros; simpa using _root_.CategoryTheory.Limits.HasColimit.isoOfEquivalence_inv_π ..

theorem CompatibilityTheory.CategoryTheory.Limits.limIsoFlipCompWhiskerLim_inv_app_app.{v₁, v₂, u₁, u₂, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] [CategoryTheory.Limits.HasLimitsOfShape J C] (X : CategoryTheory.Functor J (CategoryTheory.Functor K C)) (X__ : K) : CategoryTheory.NatTrans.app (CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv CategoryTheory.Limits.limIsoFlipCompWhiskerLim) X) X__ = CategoryTheory.Iso.inv (CategoryTheory.Limits.limitObjIsoLimitCompEvaluation X X__) := by
  intros; aesop

theorem CompatibilityTheory.CategoryTheory.Functor.RightExtension.IsPointwiseRightKanExtensionAt.isoLimit_hom_π_assoc.{v_1, u_1, v_2, u_2, v_4, u_4} {C : Type u_1} {D : Type u_2} {H : Type u_4} [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Category.{v_2, u_2} D] [CategoryTheory.Category.{v_4, u_4} H] {L : CategoryTheory.Functor C D} {F : CategoryTheory.Functor C H} {E : CategoryTheory.Functor.RightExtension L F} {Y : D} (h : CategoryTheory.Functor.RightExtension.IsPointwiseRightKanExtensionAt E Y) [CategoryTheory.Limits.HasLimit (CategoryTheory.Functor.comp (CategoryTheory.StructuredArrow.proj Y L) F)] (g : CategoryTheory.StructuredArrow Y L) {Z : H} (h__ : CategoryTheory.Functor.obj F (CategoryTheory.Functor.obj (CategoryTheory.StructuredArrow.proj Y L) g) ⟶ Z) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Iso.hom (CategoryTheory.Functor.RightExtension.IsPointwiseRightKanExtensionAt.isoLimit h)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.limit.π (CategoryTheory.Functor.comp (CategoryTheory.StructuredArrow.proj Y L) F) g) h__) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map (CategoryTheory.CostructuredArrow.left E) (CategoryTheory.StructuredArrow.hom g)) (CategoryTheory.NatTrans.app (CategoryTheory.CostructuredArrow.hom E) (CategoryTheory.StructuredArrow.right g))) h__ := by
  intros; simpa using _root_.CategoryTheory.Functor.RightExtension.IsPointwiseRightKanExtensionAt.isoLimit_hom_π_assoc ..

theorem CompatibilityTheory.SkewMonoidAlgebra.coeff_sum'.{u_1, u_2, u_3, u_4} {k : Type u_1} {G : Type u_2} [AddCommMonoid k] {k' : Type u_3} {G' : Type u_4} [AddCommMonoid k'] (f : SkewMonoidAlgebra k G) (g : G → k → SkewMonoidAlgebra k' G') : SkewMonoidAlgebra.coeff (SkewMonoidAlgebra.sum f g) = Finsupp.sum (SkewMonoidAlgebra.coeff f) fun (x1 : G) (x2 : k) => SkewMonoidAlgebra.coeff (g x1 x2) := by
  apply _root_.SkewMonoidAlgebra.coeff_sum' <;> assumption

theorem CompatibilityTheory.List.eraseP_cons.{u_1} {α : Type u_1} {p : α → Bool} {a : α} {l : List α} : List.eraseP p (a :: l) = bif p a then l else a :: List.eraseP p l := by
  intros; simpa using _root_.List.eraseP_cons ..

theorem CompatibilityTheory.CompleteSublattice.subtype_apply.{u_1} {α : Type u_1} [CompleteLattice α] (L : Sublattice α) (a : ↥L) : (Sublattice.subtype L : ↥L → α) a = (↑a : α) := by
  intros; simpa using _root_.CompleteSublattice.subtype_apply ..

theorem CompatibilityTheory.MeasureTheory.eLpNorm_indicator_const.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {c : ε} {s : Set α} (hs : MeasurableSet s) (hp : p ≠ (0 : ENNReal)) (hp_top : p ≠ ⊤) : MeasureTheory.eLpNorm (Set.indicator s fun (x : α) => c) p μ = ‖c‖ₑ * (μ : Set α → ENNReal) s ^ ((1 : ℝ) / ENNReal.toReal p) := by
  intros; apply _root_.MeasureTheory.eLpNorm_indicator_const <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.tendstoUniformlyOn_of_ae_tendsto'.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} [PseudoEMetricSpace β] {μ : MeasureTheory.Measure α} [SemilatticeSup ι] [Nonempty ι] [Countable ι] {f : ι → α → β} {g : α → β} [MeasureTheory.IsFiniteMeasure μ] (hf : ∀ (n : ι), MeasureTheory.StronglyMeasurable (f n)) (hg : MeasureTheory.StronglyMeasurable g) (hfg : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun (n : ι) => f n x) Filter.atTop (nhds (g x))) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (t : Set α), MeasurableSet t ∧ (μ : Set α → ENNReal) t ≤ ENNReal.ofReal ε ∧ TendstoUniformlyOn f g Filter.atTop tᶜ := by
  intros; apply _root_.MeasureTheory.tendstoUniformlyOn_of_ae_tendsto' <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist'.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} [PseudoEMetricSpace β] {μ : MeasureTheory.Measure α} [SemilatticeSup ι] [Nonempty ι] [Countable ι] {f : ι → α → β} {g : α → β} [MeasureTheory.IsFiniteMeasure μ] (hf : ∀ (n : ι), Measurable fun (a : α) => EDist.edist (f n a) (g a)) (hfg : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun (n : ι) => f n x) Filter.atTop (nhds (g x))) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (t : Set α), MeasurableSet t ∧ (μ : Set α → ENNReal) t ≤ ENNReal.ofReal ε ∧ TendstoUniformlyOn f g Filter.atTop tᶜ := by
  intros; apply _root_.MeasureTheory.tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist' <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.UniformIntegrable.spec'.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {p : ENNReal} {f : ι → α → β} (hp : p ≠ (0 : ENNReal)) (hp' : p ≠ ⊤) (hf : ∀ (i : ι), MeasureTheory.StronglyMeasurable (f i)) (hfu : MeasureTheory.UniformIntegrable f p μ) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (C : NNReal), ∀ (i : ι), MeasureTheory.eLpNorm (Set.indicator {x : α | C ≤ ‖f i x‖₊} (f i)) p μ ≤ ENNReal.ofReal ε := by
  intros; apply _root_.MeasureTheory.UniformIntegrable.spec' <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.MemLp.integral_indicator_norm_ge_nonneg_le_of_meas.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f : α → β} (hf : MeasureTheory.MemLp f (1 : ENNReal) μ) (hmeas : MeasureTheory.StronglyMeasurable f) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (M : ℝ), (0 : ℝ) ≤ M ∧ ∫⁻ (x : α), ‖Set.indicator {x : α | M ≤ (↑‖f x‖₊ : ℝ)} f x‖ₑ ∂μ ≤ ENNReal.ofReal ε := by
  intros; apply _root_.MeasureTheory.MemLp.integral_indicator_norm_ge_nonneg_le_of_meas <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.Multiset.map_count_True_eq_filter_card.{u_1} {α : Type u_1} (s : Multiset α) (p : α → Prop) [DecidablePred p] : Multiset.count True (Multiset.map p s) = Multiset.card (Multiset.filter p s) := by
  apply _root_.Multiset.map_count_True_eq_filter_card <;> assumption

theorem CompatibilityTheory.Module.Basis.repr_reindex.{u_1, u_2, u_3, u_6} {ι : Type u_1} {ι' : Type u_2} {R : Type u_3} {M : Type u_6} [Semiring R] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (x : M) (e : ι ≃ ι') : (Module.Basis.repr (Module.Basis.reindex b e) : M → ι' →₀ R) x = Finsupp.mapDomain (⇑e : ι → ι') ((Module.Basis.repr b : M → ι →₀ R) x) := by
  intros; ext; simp_all

theorem CompatibilityTheory.NonUnitalAlgHom.map_adjoin_singleton.{u, v, w, u_1} {F : Type u_1} (R : Type u) (A : Type v) {B : Type w} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocSemiring B] [Module R B] [FunLike F A B] [NonUnitalAlgHomClass F R A B] [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B] (f : F) (x : A) : NonUnitalSubalgebra.map f (NonUnitalAlgebra.adjoin R {x}) = NonUnitalAlgebra.adjoin R {(f : A → B) x} := by
  apply _root_.NonUnitalAlgHom.map_adjoin_singleton <;> assumption

theorem CompatibilityTheory.CategoryTheory.Limits.HasColimit.ι_isoOfEquivalence_hom_assoc.{v₁, u₁, v₂, u₂, v, u} {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] {C : Type u} [CategoryTheory.Category.{v, u} C] {F : CategoryTheory.Functor J C} [CategoryTheory.Limits.HasColimit F] {G : CategoryTheory.Functor K C} [CategoryTheory.Limits.HasColimit G] (e : J ≌ K) (w : CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) G ≅ F) (j : J) {Z : C} (h : CategoryTheory.Limits.colimit G ⟶ Z) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.ι F j) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Iso.hom (CategoryTheory.Limits.HasColimit.isoOfEquivalence e w)) h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map F (CategoryTheory.NatTrans.app (CategoryTheory.Equivalence.unit e) j)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv w) (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.inverse e) (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.functor e) j))) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.ι G (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.functor e) (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.inverse e) (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.functor e) j)))) h)) := by
  intros; simpa using _root_.CategoryTheory.Limits.HasColimit.ι_isoOfEquivalence_hom_assoc ..

theorem CompatibilityTheory.CategoryTheory.Limits.HasColimit.ι_isoOfEquivalence_inv.{v₁, u₁, v₂, u₂, v, u} {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] {C : Type u} [CategoryTheory.Category.{v, u} C] {F : CategoryTheory.Functor J C} [CategoryTheory.Limits.HasColimit F] {G : CategoryTheory.Functor K C} [CategoryTheory.Limits.HasColimit G] (e : J ≌ K) (w : CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) G ≅ F) (k : K) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.ι G k) (CategoryTheory.Iso.inv (CategoryTheory.Limits.HasColimit.isoOfEquivalence e w)) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map G (CategoryTheory.NatTrans.app (CategoryTheory.Equivalence.counitInv e) k)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom w) (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.inverse e) k)) (CategoryTheory.Limits.colimit.ι F (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.inverse e) k))) := by
  intros; simpa using _root_.CategoryTheory.Limits.HasColimit.ι_isoOfEquivalence_inv ..

theorem CompatibilityTheory.CategoryTheory.Limits.HasColimit.ι_isoOfEquivalence_hom.{v₁, u₁, v₂, u₂, v, u} {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] {C : Type u} [CategoryTheory.Category.{v, u} C] {F : CategoryTheory.Functor J C} [CategoryTheory.Limits.HasColimit F] {G : CategoryTheory.Functor K C} [CategoryTheory.Limits.HasColimit G] (e : J ≌ K) (w : CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) G ≅ F) (j : J) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.ι F j) (CategoryTheory.Iso.hom (CategoryTheory.Limits.HasColimit.isoOfEquivalence e w)) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map F (CategoryTheory.NatTrans.app (CategoryTheory.Equivalence.unit e) j)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv w) (CategoryTheory.Functor.obj (CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) (CategoryTheory.Equivalence.inverse e)) j)) (CategoryTheory.Limits.colimit.ι G (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.functor e) (CategoryTheory.Functor.obj (CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) (CategoryTheory.Equivalence.inverse e)) j)))) := by
  intros; simpa using _root_.CategoryTheory.Limits.HasColimit.ι_isoOfEquivalence_hom ..

theorem CompatibilityTheory.CategoryTheory.Limits.limitIsoSwapCompLim_hom_app.{v₁, v₂, u₁, u₂, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] [CategoryTheory.Limits.HasLimitsOfShape J C] (G : CategoryTheory.Functor J (CategoryTheory.Functor K C)) (X : K) : CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom (CategoryTheory.Limits.limitIsoSwapCompLim G)) X = CategoryTheory.CategoryStruct.comp (CategoryTheory.Iso.hom (CategoryTheory.Limits.limitObjIsoLimitCompEvaluation G X)) (CategoryTheory.Limits.limMap (CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom (CategoryTheory.Functor.flipIsoCurrySwapUncurry G)) X)) := by
  intros; aesop

theorem CompatibilityTheory.MeasureTheory.Measure.sInf_caratheodory.{u_1} {α : Type u_1} {m0 : MeasurableSpace α} {m : Set (MeasureTheory.Measure α)} (s : Set α) (hs : MeasurableSet s) : MeasurableSet s := by
  intros; simp_all [_root_.MeasureTheory.Measure.sInf_caratheodory]

theorem CompatibilityTheory.SkewMonoidAlgebra.toFinsupp_sum'.{u_1, u_2, u_3, u_4} {k : Type u_1} {G : Type u_2} [AddCommMonoid k] {k' : Type u_3} {G' : Type u_4} [AddCommMonoid k'] (f : SkewMonoidAlgebra k G) (g : G → k → SkewMonoidAlgebra k' G') : SkewMonoidAlgebra.coeff (SkewMonoidAlgebra.sum f g) = Finsupp.sum (SkewMonoidAlgebra.coeff f) fun (x1 : G) (x2 : k) => SkewMonoidAlgebra.coeff (g x1 x2) := by
  apply _root_.SkewMonoidAlgebra.toFinsupp_sum' <;> assumption

theorem CompatibilityTheory.SkewMonoidAlgebra.coeff_single_mul_of_not_exists_mul.{u_1, u_2} {k : Type u_1} {G : Type u_2} [Semiring k] [Mul G] [SMulZeroClass G k] (r : k) {g g' : G} (x : SkewMonoidAlgebra k G) (h : ¬∃ (d : G), g' = g * d) : (SkewMonoidAlgebra.coeff (SkewMonoidAlgebra.single g r * x) : G → k) g' = (0 : k) := by
  intros; apply _root_.SkewMonoidAlgebra.coeff_single_mul_of_not_exists_mul <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.Array.map_filter_eq_foldl.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → β} {p : α → Bool} {xs : Array α} : Array.map f (Array.filter p xs) = Array.foldl (fun (acc : Array β) (x : α) => bif p x then Array.push acc (f x) else acc) #[] xs := by
  intros; simpa using _root_.Array.map_filter_eq_foldl ..

theorem CompatibilityTheory.Fintype.univ_Prop : Finset.univ = {True, False} := by
  apply _root_.Fintype.univ_Prop <;> assumption

theorem CompatibilityTheory.CategoryTheory.Functor.isLimitWeightedLimCone_fac_assoc.{w, v, u, v', u'} {J : Type u} [CategoryTheory.Category.{v, u} J] {C : Type u'} [CategoryTheory.Category.{v', u'} C] (W : CategoryTheory.Functor J (Type w)) (F : CategoryTheory.Functor J C) [CategoryTheory.Limits.HasWeightedLimit W F] {Z : C} (π : ⦃j : J⦄ → CategoryTheory.Functor.obj W j → (Z ⟶ CategoryTheory.Functor.obj F j)) (hπ : ∀ ⦃j₁ j₂ : J⦄ (x : CategoryTheory.Functor.obj W j₁) (f : j₁ ⟶ j₂), CategoryTheory.CategoryStruct.comp (π x) (CategoryTheory.Functor.map F f) = π ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map W f) : (fun (X : Type w) => X) (CategoryTheory.Functor.obj W j₁) → (fun (X : Type w) => X) (CategoryTheory.Functor.obj W j₂)) x)) ⦃j : J⦄ (x : CategoryTheory.Functor.obj W j) {Z__ : C} (h : CategoryTheory.Functor.obj F j ⟶ Z__) : CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.WeightedCone.IsLimit.lift (CategoryTheory.Functor.isLimitWeightedLimCone W F) π hπ) (CategoryTheory.Functor.weightedLimObjObjπ W F x)) h = CategoryTheory.CategoryStruct.comp (π x) h := by
  intros; simpa using _root_.CategoryTheory.Functor.isLimitWeightedLimCone_fac_assoc ..

theorem CompatibilityTheory.MeasureTheory.MemLp.eLpNorm_indicator_norm_ge_pos_le.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {p : ENNReal} {f : α → β} (hf : MeasureTheory.MemLp f p μ) (hmeas : MeasureTheory.StronglyMeasurable f) {ε : ℝ} (hε : (0 : ℝ) < ε) : ∃ (M : ℝ), (0 : ℝ) < M ∧ MeasureTheory.eLpNorm (Set.indicator {x : α | M ≤ (↑‖f x‖₊ : ℝ)} f) p μ ≤ ENNReal.ofReal ε := by
  intros; apply _root_.MeasureTheory.MemLp.eLpNorm_indicator_norm_ge_pos_le <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.NonUnitalRingHom.map_sclosure.{u, v, u_1} {R : Type u} {S : Type v} [NonUnitalNonAssocSemiring R] {F : Type u_1} [FunLike F R S] [NonUnitalNonAssocSemiring S] [NonUnitalRingHomClass F R S] (f : F) (s : Set R) : NonUnitalSubsemiring.map f (NonUnitalSubsemiring.closure s) = NonUnitalSubsemiring.closure ((⇑f : R → S) '' s) := by
  apply _root_.NonUnitalRingHom.map_sclosure <;> assumption

theorem CompatibilityTheory.CategoryTheory.Limits.HasColimit.isoOfEquivalence_hom_π.{v₁, u₁, v₂, u₂, v, u} {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] {C : Type u} [CategoryTheory.Category.{v, u} C] {F : CategoryTheory.Functor J C} [CategoryTheory.Limits.HasColimit F] {G : CategoryTheory.Functor K C} [CategoryTheory.Limits.HasColimit G] (e : J ≌ K) (w : CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) G ≅ F) (j : J) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.ι F j) (CategoryTheory.Iso.hom (CategoryTheory.Limits.HasColimit.isoOfEquivalence e w)) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map F (CategoryTheory.NatTrans.app (CategoryTheory.Equivalence.unit e) j)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv w) (CategoryTheory.Functor.obj (CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) (CategoryTheory.Equivalence.inverse e)) j)) (CategoryTheory.Limits.colimit.ι G (CategoryTheory.Functor.obj (CategoryTheory.Equivalence.functor e) (CategoryTheory.Functor.obj (CategoryTheory.Functor.comp (CategoryTheory.Equivalence.functor e) (CategoryTheory.Equivalence.inverse e)) j)))) := by
  intros; simpa using _root_.CategoryTheory.Limits.HasColimit.isoOfEquivalence_hom_π ..

theorem CompatibilityTheory.CategoryTheory.Limits.colimitIsoFlipCompColim_hom_app.{v₁, v₂, u₁, u₂, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] [CategoryTheory.Limits.HasColimitsOfShape J C] (F : CategoryTheory.Functor J (CategoryTheory.Functor K C)) (X : K) : CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom (CategoryTheory.Limits.colimitIsoFlipCompColim F)) X = CategoryTheory.Iso.hom (CategoryTheory.Limits.colimitObjIsoColimitCompEvaluation F X) := by
  intros; aesop

theorem CompatibilityTheory.WithBot.not_covBy_bot.{u_1} {α : Type u_1} [Preorder α] [NoMinOrder α] {a : WithBot α} : ¬⊥ ⋖ a := by
  intros; simpa using _root_.WithBot.not_covBy_bot ..

theorem CompatibilityTheory.Finset.prod_mono_set_of_one_le.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f : ι → R} (hf : ∀ (x : ι), (1 : R) ≤ f x) : Monotone fun (s : Finset ι) => ∏ x ∈ s, f x := by
  apply _root_.Finset.prod_mono_set_of_one_le₀ <;> assumption

theorem CompatibilityTheory.Polynomial.coeff_ofFinsupp.{u} {R : Type u} [Semiring R] (p : AddMonoidAlgebra R ℕ) : _root_.Polynomial.coeff { toFinsupp := p : Polynomial R } = (⇑(AddMonoidAlgebra.coeff p) : ℕ → R) := by
  intros; simpa using _root_.Polynomial.coeff_ofFinsupp ..

theorem CompatibilityTheory.MeromorphicOn.fun_sum.{u_1, u_3, u_5} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {U : Set 𝕜} {ι : Type u_5} {s : Finset ι} {f : ι → 𝕜 → E} (h : ∀ (σ : ι), MeromorphicOn (f σ) U) : MeromorphicOn (fun (z : 𝕜) => ∑ n ∈ s, f n z) U := by
  intros; apply _root_.MeromorphicOn.fun_sum <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.CategoryTheory.Limits.colimIsoFlipCompWhiskerColim_hom_app_app.{v₁, v₂, u₁, u₂, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] [CategoryTheory.Limits.HasColimitsOfShape J C] (X : CategoryTheory.Functor J (CategoryTheory.Functor K C)) (X__ : K) : CategoryTheory.NatTrans.app (CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom CategoryTheory.Limits.colimIsoFlipCompWhiskerColim) X) X__ = CategoryTheory.Iso.hom (CategoryTheory.Limits.colimitObjIsoColimitCompEvaluation X X__) := by
  intros; aesop

theorem CompatibilityTheory.CategoryTheory.Limits.limitIsoFlipCompLim_inv_app.{v₁, v₂, u₁, u₂, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] [CategoryTheory.Limits.HasLimitsOfShape J C] (F : CategoryTheory.Functor J (CategoryTheory.Functor K C)) (X : K) : CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv (CategoryTheory.Limits.limitIsoFlipCompLim F)) X = CategoryTheory.Iso.inv (CategoryTheory.Limits.limitObjIsoLimitCompEvaluation F X) := by
  intros; aesop

theorem CompatibilityTheory.IsCompact.elim_finite_subfamily_closed.{u, v} {X : Type u} [TopologicalSpace X] {s : Set X} {ι : Type v} (hs : IsCompact s) (t : ι → Set X) (htc : ∀ (i : ι), IsClosed (t i)) (hst : s ∩ ⋂ (i : ι), t i = ∅) : ∃ (u : Finset ι), s ∩ ⋂ i ∈ u, t i = ∅ := by
  simpa only [Set.disjoint_iff_inter_eq_empty] using _root_.IsCompact.elim_finite_subfamily_closed hs t htc (Set.disjoint_iff_inter_eq_empty.2 hst)

theorem CompatibilityTheory.IsCompact.elim_directed_family_closed.{u, v} {X : Type u} [TopologicalSpace X] {s : Set X} {ι : Type v} [Nonempty ι] (hs : IsCompact s) (t : ι → Set X) (htc : ∀ (i : ι), IsClosed (t i)) (hst : s ∩ ⋂ (i : ι), t i = ∅) (hdt : Directed (fun (x1 x2 : Set X) => x1 ⊇ x2) t) : ∃ (i : ι), s ∩ t i = ∅ := by
  simpa only [Set.disjoint_iff_inter_eq_empty] using _root_.IsCompact.elim_directed_family_closed hs t htc (Set.disjoint_iff_inter_eq_empty.2 hst) hdt

theorem CompatibilityTheory.isCompact_of_finite_subfamily_closed.{u} {X : Type u} [TopologicalSpace X] {s : Set X} (h : ∀ {ι : Type u} (t : ι → Set X), (∀ (i : ι), IsClosed (t i)) → s ∩ ⋂ (i : ι), t i = ∅ → ∃ (u : Finset ι), s ∩ ⋂ i ∈ u, t i = ∅) : IsCompact s := by
  exact _root_.isCompact_of_finite_subfamily_closed (by simpa only [Set.disjoint_iff_inter_eq_empty] using @h)

theorem CompatibilityTheory.isCompact_iff_finite_subfamily_closed.{u} {X : Type u} [TopologicalSpace X] {s : Set X} : IsCompact s ↔ ∀ {ι : Type u} (t : ι → Set X), (∀ (i : ι), IsClosed (t i)) → s ∩ ⋂ (i : ι), t i = ∅ → ∃ (u : Finset ι), s ∩ ⋂ i ∈ u, t i = ∅ := by
  simpa only [Set.disjoint_iff_inter_eq_empty] using _root_.isCompact_iff_finite_subfamily_closed (s := s)

theorem CompatibilityTheory.exists_subset_nhds_of_isCompact.{u_1, u_4} {X : Type u_1} [TopologicalSpace X] [T2Space X] {ι : Type u_4} [Nonempty ι] {V : ι → Set X} (hV : Directed (fun (x1 x2 : Set X) => x1 ⊇ x2) V) (hV_cpct : ∀ (i : ι), IsCompact (V i)) {U : Set X} (hU : ∀ x ∈ ⋂ (i : ι), V i, U ∈ nhds x) : ∃ (i : ι), V i ⊆ U := by
  exact _root_.exists_subset_nhds_of_isCompact hV hV_cpct (mem_nhdsSet_iff_forall.2 hU)

theorem CompatibilityTheory.exists_subset_nhds_of_isCompact'.{u, u_1} {X : Type u} {ι : Type u_1} [TopologicalSpace X] [Nonempty ι] {V : ι → Set X} (hV : Directed (fun (x1 x2 : Set X) => x1 ⊇ x2) V) (hV_cpct : ∀ (i : ι), IsCompact (V i)) (hV_closed : ∀ (i : ι), IsClosed (V i)) {U : Set X} (hU : ∀ x ∈ ⋂ (i : ι), V i, U ∈ nhds x) : ∃ (i : ι), V i ⊆ U := by
  exact _root_.exists_subset_nhds_of_isCompact' hV hV_cpct hV_closed (mem_nhdsSet_iff_forall.2 hU)

theorem CompatibilityTheory.exists_subset_nhds_of_compactSpace.{u, u_1} {X : Type u} {ι : Type u_1} [TopologicalSpace X] [CompactSpace X] [Nonempty ι] {V : ι → Set X} (hV : Directed (fun (x1 x2 : Set X) => x1 ⊇ x2) V) (hV_closed : ∀ (i : ι), IsClosed (V i)) {U : Set X} (hU : ∀ x ∈ ⋂ (i : ι), V i, U ∈ nhds x) : ∃ (i : ι), V i ⊆ U := by
  exact _root_.exists_subset_nhds_of_compactSpace hV hV_closed (mem_nhdsSet_iff_forall.2 hU)

theorem CompatibilityTheory.Real.monotoneOn_posLog : MonotoneOn Real.posLog (Set.Ici (0 : ℝ)) := by
  exact _root_.Real.monotoneOn_posLog.mono (Set.Ici_subset_Ici.2 (by norm_num))

theorem CompatibilityTheory.Real.posLog_le_posLog {x y : ℝ} (hx : (0 : ℝ) ≤ x) (hxy : x ≤ y) : Real.posLog x ≤ Real.posLog y := by
  exact _root_.Real.posLog_le_posLog (by linarith) hxy

theorem CompatibilityTheory.MeasureTheory.MemLp.mul.{u_1, u_2} {α : Type u_1} {x__ : MeasurableSpace α} {𝕜 : Type u_2} [NormedRing 𝕜] {μ : MeasureTheory.Measure α} {p q r : ENNReal} {f φ : α → 𝕜} (hf : MeasureTheory.MemLp f q μ) (hφ : MeasureTheory.MemLp φ p μ) [hpqr : ENNReal.HolderTriple p q r] : MeasureTheory.MemLp (φ * f) r μ := by
  exact _root_.MeasureTheory.MemLp.mul hφ hf

theorem CompatibilityTheory.MeasureTheory.MemLp.mul'.{u_1, u_2} {α : Type u_1} {x__ : MeasurableSpace α} {𝕜 : Type u_2} [NormedRing 𝕜] {μ : MeasureTheory.Measure α} {p q r : ENNReal} {f φ : α → 𝕜} (hf : MeasureTheory.MemLp f q μ) (hφ : MeasureTheory.MemLp φ p μ) [hpqr : ENNReal.HolderTriple p q r] : MeasureTheory.MemLp (fun (x : α) => φ x * f x) r μ := by
  exact _root_.MeasureTheory.MemLp.mul hφ hf

theorem CompatibilityTheory.MeasureTheory.MemLp.smul.{u_1, u_2, u_3} {𝕜 : Type u_1} {α : Type u_2} {E : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E] {p q r : ENNReal} {f : α → E} {φ : α → 𝕜} (hf : MeasureTheory.MemLp f q μ) (hφ : MeasureTheory.MemLp φ p μ) [hpqr : ENNReal.HolderTriple p q r] : MeasureTheory.MemLp (φ • f) r μ := by
  exact _root_.MeasureTheory.MemLp.smul hφ hf

theorem CompatibilityTheory.JoinedIn.map.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] [TopologicalSpace Y] {x y : X} {F : Set X} (h : JoinedIn F x y) {f : X → Y} (hf : Continuous f) : JoinedIn (f '' F) (f x) (f y) := by
  exact _root_.JoinedIn.map h hf.continuousOn

theorem CompatibilityTheory.HasSummableGeomSeries.summable_geometric_of_norm_lt_one.{u_4} {K : Type u_4} {inst__ : NormedRing K} [self : HasSummableGeomSeries K] (ξ : K) : ‖ξ‖ < (1 : ℝ) → Summable fun (n : ℕ) => ξ ^ n := by
  exact fun h => _root_.summable_geometric_of_norm_lt_one h

theorem CompatibilityTheory.Function.Injective.encard_range.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → β} (hf : Function.Injective f) : ENat.card α ≤ Set.encard (Set.range f) := by
  exact (_root_.Function.Injective.encard_range hf).ge

theorem CompatibilityTheory.List.tfae_cons_of_mem {a b : Prop} {l : List Prop} (h : b ∈ l) : List.TFAE (a :: l) ↔ (a ↔ b) ∧ List.TFAE l := by
  exact List.tfae_cons h

theorem CompatibilityTheory.WellFounded.not_rel_apply_succ.{u_1} {α : Type u_1} {r : α → α → Prop} [h : IsWellFounded α r] (f : ℕ → α) : ∃ (n : ℕ), ¬r (f (n + (1 : ℕ))) (f n) := by
  exact @_root_.WellFounded.not_rel_apply_succ _ _ h.wf f

theorem CompatibilityTheory.Order.IsSuccLimit.lt_iff_exists_lt.{u_1} {α : Type u_1} {a b : α} [LinearOrder α] (h : Order.IsSuccLimit b) : a < b ↔ ∃ c < b, a < c := by
  exact (_root_.Order.IsSuccLimit.lt_iff_exists_lt h).trans ⟨fun ⟨c, h₁, h₂⟩ => ⟨c, h₂, h₁⟩, fun ⟨c, h₁, h₂⟩ => ⟨c, h₂, h₁⟩⟩

theorem CompatibilityTheory.Order.IsSuccPrelimit.lt_iff_exists_lt.{u_1} {α : Type u_1} {a b : α} [LinearOrder α] (h : Order.IsSuccPrelimit b) : a < b ↔ ∃ c < b, a < c := by
  exact (_root_.Order.IsSuccPrelimit.lt_iff_exists_lt h).trans ⟨fun ⟨c, h₁, h₂⟩ => ⟨c, h₂, h₁⟩, fun ⟨c, h₁, h₂⟩ => ⟨c, h₂, h₁⟩⟩

theorem CompatibilityTheory.not_covBy.{u_1} {α : Type u_1} [LT α] {a b : α} [DenselyOrdered α] : ¬a ⋖ b := by
  exact _root_.not_covBy.2 fun h => exists_between h

theorem CompatibilityTheory.Algebra.isMulCommutative_adjoin.{uR, uA} (R : Type uR) {A : Type uA} [CommSemiring R] [Semiring A] [Algebra R A] {s : Set A} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsMulCommutative ↥(Algebra.adjoin R s) := by
  exact _root_.Algebra.isMulCommutative_adjoin R (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.NonUnitalAlgebra.isMulCommutative_adjoin.{u_1, u_2} (R : Type u_1) {A : Type u_2} [CommSemiring R] [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {s : Set A} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsMulCommutative ↥(NonUnitalAlgebra.adjoin R s) := by
  exact _root_.NonUnitalAlgebra.isMulCommutative_adjoin R (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.List.dropLast_take.{u_1} {α : Type u_1} {i : ℕ} {l : List α} (h : i < List.length l) : List.dropLast (List.take i l) = List.take (i - (1 : ℕ)) l := by
  exact _root_.List.dropLast_take (Nat.le_of_lt h)

theorem CompatibilityTheory.Monotone.convex_lt.{u_1, u_2, u_4} {𝕜 : Type u_1} {E : Type u_2} {β : Type u_4} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [LinearOrder E] [IsOrderedAddMonoid E] [PartialOrder β] [Module 𝕜 E] [PosSMulMono 𝕜 E] {f : E → β} (hf : Monotone f) (r : β) : Convex 𝕜 {x : E | f x ≤ r} := by
  exact hf.convex_le r

theorem CompatibilityTheory.Monotone.convex_gt.{u_1, u_2, u_4} {𝕜 : Type u_1} {E : Type u_2} {β : Type u_4} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [LinearOrder E] [IsOrderedAddMonoid E] [PartialOrder β] [Module 𝕜 E] [PosSMulMono 𝕜 E] {f : E → β} (hf : Monotone f) (r : β) : Convex 𝕜 {x : E | f x ≤ r} := by
  exact hf.convex_le r

theorem CompatibilityTheory.UpperHalfPlane.le_dist_iff_le_dist_coe_center {z w : UpperHalfPlane} {r : ℝ} : r < Dist.dist z w ↔ UpperHalfPlane.im w * Real.sinh r < Dist.dist (↑z : ℂ) (↑(UpperHalfPlane.center w r) : ℂ) := by
  exact UpperHalfPlane.lt_dist_iff_lt_dist_coe_center

theorem CompatibilityTheory.infinite_zpowers.{u_3} {α : Type u_3} [Group α] {a : α} : Set.Infinite (↑(Subgroup.zpowers a) : Set α) ↔ ¬IsOfFinOrder a := by
  exact Set.infinite_coe_iff.symm.trans _root_.infinite_zpowers

theorem CompatibilityTheory.infinite_zmultiples.{u_3} {α : Type u_3} [AddGroup α] {a : α} : Set.Infinite (↑(AddSubgroup.zmultiples a) : Set α) ↔ ¬IsOfFinAddOrder a := by
  exact Set.infinite_coe_iff.symm.trans _root_.infinite_zmultiples

theorem CompatibilityTheory.IsLocalization.isMaximal_of_isMaximal_disjoint.{u_1, u_2} {R : Type u_1} {S : Type u_2} [CommRing R] [CommRing S] (y : R) [Algebra R S] [IsLocalization.Away y S] [IsJacobsonRing R] (I : Ideal R) (hI : Ideal.IsMaximal I) (hy : y ∉ I) : Ideal.IsMaximal (Ideal.map (Algebra.algebraMap R S) I) := by
  exact _root_.IsLocalization.isMaximal_of_isMaximal_disjoint (Submonoid.powers y) S I ((Ideal.disjoint_powers_iff_notMem y hI.isPrime.isRadical).2 hy)

theorem CompatibilityTheory.Ideal.ncard_primesOver_mul_card_inertia_mul_finrank.{u_1, u_2, u_3} {R : Type u_1} {S : Type u_2} {G : Type u_3} [CommRing R] [CommRing S] [Algebra R S] [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G] (p : Ideal R) [Ideal.IsPrime p] (P : Ideal S) [Ideal.LiesOver P p] [Ideal.IsPrime P] [PerfectField (Ideal.ResidueField p)] : Set.ncard (Ideal.primesOver p S) * Nat.card ↥(Ideal.inertia G P) * Ideal.inertiaDeg P R = Nat.card G := by
  haveI := IsGaloisGroup.isInvariant (G := G) (A := R) (B := S); haveI : Algebra.IsIntegral R S := Algebra.IsInvariant.isIntegral R S G; exact _root_.Ideal.ncard_primesOver_mul_card_inertia_mul_finrank p P

theorem CompatibilityTheory.Set.centralizer_centralizer_comm_of_comm.{u_1} {M : Type u_1} {S : Set M} [Mul M] (h_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (x : M) : x ∈ Set.centralizer (Set.centralizer S) → ∀ y ∈ Set.centralizer (Set.centralizer S), x * y = y * x := by
  exact _root_.Set.centralizer_centralizer_comm_of_comm (fun x hx y hy _ => h_comm x hx y hy) x

theorem CompatibilityTheory.isDedekindDomainDvr.of_formallyUnramified.{u_1, u_2} (A : Type u_1) (B : Type u_2) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [IsDedekindDomain A] [IsDomain B] [Algebra.FormallyUnramified A B] : IsDedekindDomainDvr B := by
  haveI := IsDedekindDomain.of_formallyUnramified A B; infer_instance

theorem CompatibilityTheory.Subgroup.isMulCommutative_closure.{u_1} {G : Type u_1} [Group G] {k : Set G} (hcomm : ∀ x ∈ k, ∀ y ∈ k, x * y = y * x) : IsMulCommutative ↥(Subgroup.closure k) := by
  exact _root_.Subgroup.isMulCommutative_closure  (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.Subsemiring.isMulCommutative_closure.{u_1} {R' : Type u_1} [Semiring R'] {s : Set R'} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsMulCommutative ↥(Subsemiring.closure s) := by
  exact _root_.Subsemiring.isMulCommutative_closure  (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.NonUnitalSubring.isMulCommutative_closure.{u_1} {R : Type u_1} [NonUnitalRing R] {s : Set R} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsMulCommutative ↥(NonUnitalSubring.closure s) := by
  exact _root_.NonUnitalSubring.isMulCommutative_closure  (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.Subring.isMulCommutative_closure.{u_1} {R : Type u_1} [Ring R] {s : Set R} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsMulCommutative ↥(Subring.closure s) := by
  exact _root_.Subring.isMulCommutative_closure  (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.NonUnitalSubsemiring.isMulCommutative_closure.{u_1} {R : Type u_1} [NonUnitalSemiring R] {s : Set R} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsMulCommutative ↥(NonUnitalSubsemiring.closure s) := by
  exact _root_.NonUnitalSubsemiring.isMulCommutative_closure  (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.AddSubgroup.isAddCommutative_closure.{u_1} {G : Type u_1} [AddGroup G] {k : Set G} (hcomm : ∀ x ∈ k, ∀ y ∈ k, x + y = y + x) : IsAddCommutative ↥(AddSubgroup.closure k) := by
  exact _root_.AddSubgroup.isAddCommutative_closure  (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.MeasureTheory.ProbabilityMeasure.toMeasure_map.{u_1, u_2} {Ω : Type u_1} {Ω' : Type u_2} [MeasurableSpace Ω] [MeasurableSpace Ω'] (ν : MeasureTheory.ProbabilityMeasure Ω) {f : Ω → Ω'} (hf : AEMeasurable f (↑ν : MeasureTheory.Measure Ω)) : (↑(MeasureTheory.ProbabilityMeasure.map ν hf) : MeasureTheory.Measure Ω') = MeasureTheory.Measure.map f (↑ν : MeasureTheory.Measure Ω) := by
  exact _root_.MeasureTheory.ProbabilityMeasure.toMeasure_map ν

theorem CompatibilityTheory.Submonoid.isMulCommutative_closure.{u_1} (M : Type u_1) [Monoid M] {s : Set M} (hcomm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) : IsMulCommutative ↥(Submonoid.closure s) := by
  exact _root_.Submonoid.isMulCommutative_closure M (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.Subsemigroup.isMulCommutative_closure.{u_1} (M : Type u_1) [Semigroup M] {s : Set M} (hcomm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) : IsMulCommutative ↥(Subsemigroup.closure s) := by
  exact _root_.Subsemigroup.isMulCommutative_closure M (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.AddSubmonoid.isAddCommutative_closure.{u_1} (M : Type u_1) [AddMonoid M] {s : Set M} (hcomm : ∀ a ∈ s, ∀ b ∈ s, a + b = b + a) : IsAddCommutative ↥(AddSubmonoid.closure s) := by
  exact _root_.AddSubmonoid.isAddCommutative_closure M (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.AddSubsemigroup.isAddCommutative_closure.{u_1} (M : Type u_1) [AddSemigroup M] {s : Set M} (hcomm : ∀ a ∈ s, ∀ b ∈ s, a + b = b + a) : IsAddCommutative ↥(AddSubsemigroup.closure s) := by
  exact _root_.AddSubsemigroup.isAddCommutative_closure M (fun x hx y hy _ => hcomm x hx y hy)

instance (priority := 50) CompatibilityTheory.isWellFounded_of_wellFounded {α : Type*} (r : α → α → Prop)
    [h : WellFounded r] : IsWellFounded α r := ⟨h⟩

instance (priority := 50) CompatibilityTheory.wellFounded_of_isWellFounded {α : Type*} (r : α → α → Prop)
    [h : IsWellFounded α r] : WellFounded r := h.wf

attribute [bound] mul_le_one₀

attribute [norm_cast] CompatibilityTheory.MvPolynomial.coeff_coe

attribute [simp]
  CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence_inverse
  CompatibilityTheory.DirectSum.decompose_bracket
  CompatibilityTheory.infinite_zpowers
  Equiv.finsetCongr_trans
  Filter.bliminf_or_le_inf_aux_right
  Filter.bliminf_sup_le_or_aux_left
  Isometry.extensionHom_coe
  LowerAdjoint.closure_le_closed_iff_le
  SSet.yonedaEquiv_symm_comp
  SkewMonoidAlgebra.sum_add
  CategoryTheory.CategoryOfElements.costructuredArrowULiftYonedaEquivalence_inverse_obj
  CategoryTheory.CategoryOfElements.map_π
  Filter.bliminf_sup_le_and_aux_left
  Filter.bliminf_sup_le_or_aux_right
  SSet.Subcomplex.yonedaEquiv_toOfSimplex
  SkewMonoidAlgebra.sum_ite_eq'
  StarAlgEquiv.toStarRingEquiv_eq_coe
  CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ_hom_app
  Filter.bliminf_sup_le_and_aux_right
  SkewMonoidAlgebra.sum_single_index
  TensorProduct.dualDistribInvOfBasis_apply
  CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ_inv_app
  CategoryTheory.CategoryOfElements.structuredArrowEquivalence_functor
  Filter.bliminf_sup_le_inf_aux_left
  Fin.coe_of_injective_castLE_symm
  SkewMonoidAlgebra.sum_zero
  Subgroup.Commensurable.commensurator'_mem_iff
  modelWithCornersEuclideanHalfSpace_toFun
  CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence_functor
  CategoryTheory.CategoryOfElements.structuredArrowEquivalence_inverse
  CategoryTheory.Limits.colimit.pre_desc_assoc
  CompatibilityTheory.infinite_zmultiples
  Equiv.finsetCongr_symm
  Filter.bliminf_or_le_inf_aux_left
  Filter.bliminf_sup_le_inf_aux_right
  Fin.coe_of_injective_castSucc_symm
  SkewMonoidAlgebra.sum_zero_index

attribute [simp 1100] CompatibilityTheory.Module.Basis.repr_reindex

end
