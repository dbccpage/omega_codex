import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.Adjunction
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

open HomologicalComplex
namespace Formal
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A]

lemma quasiIso_natIso {E : Type*} [Category* E] {F G : E ⥤ ChainComplex C ℕ} (e : F ≅ G) {X Y : E} (f : X ⟶ Y) :
    QuasiIso (F.map f) ↔ QuasiIso (G.map f) := quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso e (Arrow.mk f))

section five
open HomologySequence ComposableArrows Abelian
variable {S T : ShortComplex (ChainComplex C ℕ)} (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) {c : ℕ}
include hS hT

lemma _root_.ArtinAllFields.GammaSpaceModel.ConnMap.τ₂ (h₁ : ConnMap c φ.τ₁) (h₃ : ConnMap c φ.τ₃) : ConnMap c φ.τ₂ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · cases i with
    | zero =>
      exact epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ 0) (composableArrows₂_exact hT 0) (epi_homologyMap_zero hS)
        (h₁.epi _ hi) (h₃.epi _ hi)
    | succ i =>
      exact epi_of_epi_of_epi_of_mono ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT (i + 1) i rfl))
        (composableArrows₅_exact hS (i + 1) i rfl).δlast.δlast (composableArrows₅_exact hT (i + 1) i rfl).δlast.δlast
        (h₁.epi _ hi) (h₃.epi _ hi) (h₁.mono _ hi)
  · exact mono_of_epi_of_mono_of_mono ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT (i + 1) i rfl))
      (composableArrows₅_exact hS (i + 1) i rfl).δ₀.δ₀ (composableArrows₅_exact hT (i + 1) i rfl).δ₀.δ₀
      (h₃.epi _ hi) (h₁.mono _ hi) (h₃.mono _ hi)

lemma _root_.ArtinAllFields.GammaSpaceModel.ConnMap.τ₁ (h₂ : ConnMap c φ.τ₂) (h₃ : ConnMap (c + 1) φ.τ₃) : ConnMap c φ.τ₁ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · exact epi_of_epi_of_epi_of_mono ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT (i + 1) i rfl))
      (composableArrows₅_exact hS (i + 1) i rfl).δ₀.δ₀ (composableArrows₅_exact hT (i + 1) i rfl).δ₀.δ₀
      (h₃.epi (i + 1) (by omega)) (h₂.epi _ hi) (h₃.mono i (by omega))
  · exact mono_of_epi_of_mono_of_mono ((δ₀Functor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT (i + 1) i rfl))
      (composableArrows₅_exact hS (i + 1) i rfl).δ₀.δlast (composableArrows₅_exact hT (i + 1) i rfl).δ₀.δlast
      (h₂.epi _ hi) (h₃.mono (i + 1) (by omega)) (h₂.mono i hi)
end five

lemma shortExact_cokernel {X Y : C} (f : X ⟶ Y) [h : Mono f] : (ShortComplex.cokernelSequence f).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact f, mono_f := h }

lemma shortExact_square {X Y Z W : C} {f : X ⟶ Y} {g : X ⟶ Z} {u : Y ⟶ W} {v : Z ⟶ W} [Mono f] (s : IsPushout f g u v) :
    s.shortComplex.ShortExact :=
  { exact := s.exact_shortComplex, epi_g := s.epi_shortComplex_g, mono_f := mono_of_mono_fac (biprod.lift_fst f (-g)) }

lemma shortExact_push {S : ShortComplex C} (hS : S.ShortExact) {Z W : C} {g : S.X₁ ⟶ Z} {u : S.X₂ ⟶ W} {v : Z ⟶ W}
    (s : IsPushout S.f g u v) {r : W ⟶ S.X₃} (h : u ≫ r = S.g) (w : v ≫ r = 0) : (ShortComplex.mk v r w).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have := epi_of_epi_fac h
  have : Mono v := Abelian.mono_inr_of_isColimit _ _ s.isColimit
  exact ⟨ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' r w fun k hk =>
    ⟨hS.exact.desc (u ≫ k) (by rw [s.w_assoc, hk, comp_zero]), s.hom_ext (by simp [reassoc_of% h]) (by simp [reassoc_of% w, hk])⟩)⟩

lemma shortExact_triple {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] {h : X ⟶ Z} (e : f ≫ g = h) :
    ∃ (u : cokernel f ⟶ cokernel h) (v : cokernel h ⟶ cokernel g) (w : _), (ShortComplex.mk u v w).ShortExact := by
  subst e
  have E := kernelCokernelCompSequence_exact f g
  exact ⟨_, _, _, .mk' (E.exact 3) ((E.exact 2).mono_g ((isZero_kernel_of_mono g).eq_of_src _ _))
    (epi_of_epi_fac (show cokernel.π _ ≫ cokernel.map (f ≫ g) g f (𝟙 _) (by simp) = cokernel.π g by simp))⟩

lemma connMap_pushout {X Y Z W : ChainComplex C ℕ} {f : X ⟶ Y} {g : X ⟶ Z} {u : Y ⟶ W} {v : Z ⟶ W} [Mono f] (s : IsPushout f g u v)
    (c : ℕ) : (ConnMap c f ↔ ConnMap c v) ∧ (ConnMap c g ↔ ConnMap c u) := by
  obtain ⟨r, h, w⟩ := s.exists_desc (cokernel.π f) 0 (by simp)
  have hS := shortExact_cokernel f
  have hT := shortExact_push hS s h w
  let φ : ShortComplex.cokernelSequence f ⟶ .mk v r w := ⟨g, u, 𝟙 _, s.w.symm, h.trans (Category.comp_id _).symm⟩
  have i {c} : ConnMap c (𝟙 (cokernel f)) := .of_quasiIso inferInstance
  exact ⟨(connMap_f_iff hS c).trans (connMap_f_iff hT c).symm, fun h => .τ₂ φ hS hT h i, fun h => .τ₁ φ hS hT h i⟩

lemma quasiIso_iff_connMap {K L : ChainComplex C ℕ} (f : K ⟶ L) : QuasiIso f ↔ ∀ c, ConnMap c f :=
  ⟨fun h _ => .of_quasiIso h, ConnMap.quasiIso⟩

lemma connMap_map_iff (F : A ⥤ C) [F.Additive] [F.PreservesHomology] {K L : ChainComplex A ℕ} (f : K ⟶ L) (c : ℕ) :
    ConnMap c ((F.mapHomologicalComplex _).map f) ↔
      (∀ i < c, Epi (F.map (homologyMap f i))) ∧ ∀ i, i + 1 < c → Mono (F.map (homologyMap f i)) := by
  have e (i : ℕ) := Arrow.isoOfNatIso (homologyExactIso F _ i) (Arrow.mk f)
  have a (i : ℕ) := (MorphismProperty.epimorphisms C).arrow_mk_iso_iff (e i)
  have b (i : ℕ) := (MorphismProperty.monomorphisms C).arrow_mk_iso_iff (e i)
  exact ⟨fun h => ⟨fun i hi => (a i).1 (h.1 i hi), fun i hi => (b i).1 (h.2 i hi)⟩,
    fun h => ⟨fun i hi => (a i).2 (h.1 i hi), fun i hi => (b i).2 (h.2 i hi)⟩⟩

lemma connMap_each (F : A ⥤ C) [F.Additive] [F.PreservesHomology] {M N : SimplicialObject A} {f : M ⟶ N} {c : ℕ}
    (h : ConnMap c ((alternatingFaceMapComplex A).map f)) : ConnMap c ((each _ F ⋙ alternatingFaceMapComplex C).map f) :=
  .of_natIso (alternatingFaceMapComplexMapIso F) <| (connMap_map_iff F _ c).2
    ⟨fun i hi => have := h.1 i hi; inferInstance, fun i hi => have := h.2 i hi; inferInstance⟩

lemma connMap_of_eval {J : Type*} [Category* J] {M N : SimplicialObject (J ⥤ C)} (f : M ⟶ N) {c : ℕ}
    (h : ∀ j, ConnMap c ((each _ ((evaluation J C).obj j) ⋙ alternatingFaceMapComplex C).map f)) :
    ConnMap c ((alternatingFaceMapComplex _).map f) :=
  have k (j : J) := (connMap_map_iff ((evaluation J C).obj j) _ c).1 ((h j).of_natIso (alternatingFaceMapComplexMapIso _).symm)
  ⟨fun i hi => (NatTrans.epi_iff_epi_app _).2 fun j => (k j).1 i hi, fun i hi => (NatTrans.mono_iff_mono_app _).2 fun j => (k j).2 i hi⟩

lemma connMap_exact (F : A ⥤ SimplicialObject C) [(F ⋙ alternatingFaceMapComplex C).Additive]
    (hF : ∀ S : ShortComplex A, S.ShortExact → (S.map (F ⋙ alternatingFaceMapComplex C)).ShortExact)
    {M N : SimplicialObject A} {f : M ⟶ N} {c : ℕ} (h : ConnMap c ((alternatingFaceMapComplex A).map f)) :
    ConnMap c ((each _ F ⋙ diagonal C ⋙ alternatingFaceMapComplex C).map f) := by
  refine connMap_diagonal' ((each _ F).map f) c fun a => ?_
  have := (((F ⋙ alternatingFaceMapComplex C) ⋙ eval C _ a).exact_tfae.out 1 3 rfl rfl).1 fun S hS => (hF S hS).map_of_exact (eval C _ a)
  exact connMap_each ((F ⋙ alternatingFaceMapComplex C) ⋙ eval C _ a) (h.of_le (Nat.sub_le _ _))

lemma shift_of_shortExact {E : Type*} [Category* E] {S : ShortComplex (E ⥤ ChainComplex C ℕ)} (hS : S.ShortExact)
    (h : ∀ X i, IsZero ((S.X₂.obj X).homology i)) : IsZero (S.X₃ ⋙ homologyFunctor C _ 0) ∧
      ∀ i, Nonempty (S.X₃ ⋙ homologyFunctor C _ (i + 1) ≅ S.X₁ ⋙ homologyFunctor C _ i) := by
  have s (X : E) := hS.map_of_exact ((evaluation _ _).obj X)
  refine ⟨Functor.isZero _ fun X => @IsZero.of_epi _ _ _ _ _ _ (epi_homologyMap_zero (s X)) (h X 0), fun i => ⟨?_⟩⟩
  exact NatIso.ofComponents (fun X => (s X).δIso (i + 1) i rfl (h X _) (h X _)) fun f =>
    (HomologySequence.δ_naturality (S.mapNatTrans ((evaluation _ _).map f)) (s _) (s _) (i + 1) i rfl).symm

def diagonalEach {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E) : each _ (each _ F) ⋙ diagonal E ≅ diagonal C ⋙ each _ F :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by simp [diagonal])) fun f => by ext; simp [diagonal]

def diagonalAssoc {C E : Type*} [Category* C] [Category* E] (F : C ⥤ SimplicialObject E) :
    each _ (each _ F ⋙ diagonal E) ⋙ diagonal E ≅ diagonal C ⋙ each _ F ⋙ diagonal E :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by simp [diagonal])) fun f => by ext; simp [diagonal]

variable {R : Type} [CommRing R]

lemma connMap_whiskerLeft (P : SimplicialObject (ModuleCat.{0} R)) (hP : ∀ n, Module.Flat R (P.obj n))
    {M N : SimplicialObject (ModuleCat.{0} R)} {f : M ⟶ N} {c : ℕ} (h : ConnMap c ((alternatingFaceMapComplex _).map f)) :
    ConnMap c ((tensorLeft P ⋙ alternatingFaceMapComplex _).map f) := by
  have e {E : Type 1} [Category.{0} E] [MonoidalCategory E] (P : SimplicialObject E) :
      (P ⋙ curriedTensor E ⋙ Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).flip ⋙ diagonal E ≅ tensorLeft P :=
    NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by simp [diagonal, MonoidalCategory.tensorHom_def]))
      fun f => by ext; simp [diagonal]
  refine .of_natIso (Functor.isoWhiskerRight (e P) _) (connMap_diagonal _ c fun a => ?_)
  exact connMap_each (tensorLeft (P _⦋a⦌)) (h.of_le (Nat.sub_le _ _))

lemma connMap_whiskerRight (P : SimplicialObject (ModuleCat.{0} R)) (hP : ∀ n, Module.Flat R (P.obj n))
    {M N : SimplicialObject (ModuleCat.{0} R)} {f : M ⟶ N} {c : ℕ} (h : ConnMap c ((alternatingFaceMapComplex _).map f)) :
    ConnMap c ((tensorRight P ⋙ alternatingFaceMapComplex _).map f) :=
  (connMap_whiskerLeft P hP h).of_natIso (Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight P) _)

variable {K L : ChainComplex (ModuleCat.{0} R) ℕ} [∀ n, Module.Free R (K.X n)] [∀ n, Module.Free R (L.X n)] (f : K ⟶ L)

lemma quasiIso_map_of_free (F : ModuleCat.{0} R ⥤ C) [F.Additive] (h : QuasiIso f) : QuasiIso ((F.mapHomologicalComplex _).map f) := by
  obtain ⟨e, rfl⟩ := (ChainComplex.quasiIso_iff_of_projective f).1 h
  exact inferInstanceAs (QuasiIso (F.mapHomotopyEquiv e).hom)

def Over (M : ModuleCat.{0} R) : Prop := QuasiIso (((tensorLeft M).mapHomologicalComplex _).map f)

omit [∀ n, Module.Free R (K.X n)] [∀ n, Module.Free R (L.X n)] in
lemma over_iff {S : Type} [CommRing S] (φ : R →+* S) (h : Function.Surjective φ) :
    Over f (.of R (R ⧸ RingHom.ker φ)) ↔ QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex _).map f) := by
  let := φ.toAlgebra
  have e : ModuleCat.of R (R ⧸ RingHom.ker φ) ≅ (ModuleCat.restrictScalars φ).obj (.of S S) :=
    ((Algebra.linearMap R S).quotKerEquivOfSurjective h).toModuleIso
  refine (quasiIso_natIso (NatIso.mapHomologicalComplex ((curriedTensor _).mapIso e) _) f).trans ?_
  rw [← quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat.{0} R) Ab),
    ← quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat.{0} S) Ab)]
  exact quasiIso_natIso (NatIso.mapHomologicalComplex (F := tensorLeft ((ModuleCat.restrictScalars φ).obj (.of S S)) ⋙ forget₂ _ Ab)
    (G := ModuleCat.extendScalars φ ⋙ forget₂ _ Ab) (Iso.refl _) _) f

lemma Over.extension {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (h₁ : Over f S.X₁) (h₃ : Over f S.X₃) : Over f S.X₂ := by
  let a := NatTrans.mapHomologicalComplex ((curriedTensor _).map S.f) (.down ℕ)
  let b := NatTrans.mapHomologicalComplex ((curriedTensor _).map S.g) (.down ℕ)
  let T (K : ChainComplex (ModuleCat.{0} R) ℕ) := ShortComplex.mk (a.app K) (b.app K) (hom_ext _ _ fun n => (S.map (tensorRight (K.X n))).zero)
  have hT (K : ChainComplex (ModuleCat.{0} R) ℕ) [∀ n, Module.Free R (K.X n)] : (T K).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun n => hS.map_of_exact (tensorRight (K.X n))
  exact ConnMap.quasiIso fun c => ConnMap.τ₂ (S := T K) (T := T L) ⟨_, _, _, a.naturality f, b.naturality f⟩ (hT K) (hT L)
    (.of_quasiIso h₁) (.of_quasiIso h₃)

open Pointwise in
lemma Over.pow {a : R} (ha : a ∈ nonZeroDivisors R) (h : Over f (.of R (R ⧸ Ideal.span {a}))) (n : ℕ) :
    Over f (.of R (R ⧸ Ideal.span {a ^ (n + 1)})) := by
  induction n with
  | zero => rwa [pow_one]
  | succ n ih =>
    rw [show Ideal.span {a ^ (n + 1 + 1)} = a • Ideal.span {a ^ (n + 1)} by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.span_singleton_mul_span_singleton, ← pow_succ']]
    have e := Ideal.exact_mulQuot_quotOfMul (a := a) (Ideal.span {a ^ (n + 1)})
    exact Over.extension f (ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero _ _ e.linearMap_comp_eq_zero) e
      (Ideal.mulQuot_injective _ ha) (Ideal.quotOfMul_surjective _)) ih h

lemma long_exact_sequence_of_quasiIso {S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)} (hS : S.ShortExact) {W} {u : S.X₂ ⟶ W} {r : W ⟶ S.X₃}
    (_ : QuasiIso r) (h : u ≫ r = S.g) (i : ℕ) :
    Function.Exact (homologyMap r (i + 1) ≫ hS.δ (i + 1) i rfl) (homologyMap S.f i) ∧ Function.Exact (homologyMap S.f i) (homologyMap u i) ∧
    Function.Exact (homologyMap u (i + 1)) (homologyMap r (i + 1) ≫ hS.δ (i + 1) i rfl) ∧ Function.Surjective (homologyMap u 0) := by
  have b (i : ℕ) := ConcreteCategory.bijective_of_isIso (homologyMap r i)
  have e (i : ℕ) (x) : homologyMap S.g i x = homologyMap r i (homologyMap u i x) := by rw [← h, homologyMap_comp]; rfl
  have E {T : ShortComplex (ModuleCat.{0} R)} := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1
  refine ⟨fun x => (E (hS.homology_exact₁ (i + 1) i rfl) x).trans (b _).2.exists, fun x => Iff.trans ?_ (E (hS.homology_exact₂ i) x),
    fun x => (E (hS.homology_exact₃ (i + 1) i rfl) (homologyMap r _ x)).trans (exists_congr fun y => ?_), fun x => ?_⟩
  · exact ((e i x).congr_left.trans (map_eq_zero_iff _ (b i).1)).symm
  · exact (e _ y).congr_left.trans (b _).1.eq_iff
  · obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 (epi_homologyMap_zero hS) (homologyMap r 0 x)
    exact ⟨y, (b 0).1 ((e 0 y).symm.trans hy)⟩

end Formal
end ArtinAllFields.GammaSpaceModel
