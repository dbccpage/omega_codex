import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.PatchedElements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsIsogeny
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison.AugmentedKoszul
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.S1OffOrdPGen
open CategoryTheory ArtinAllFields.EF

theorem comm_all {A ι : Type} [Field A] {C C' : ArtinAllFields.OperatorCalculus.Cx A} (f : C ⟶ C') (a : ι → End C) (a' : ι → End C')
    (h : ∀ k, f ≫ a' k = a k ≫ f) (T : FreeAlgebra A ι) :
    f ≫ (FreeAlgebra.lift A a' T : C' ⟶ C') = (FreeAlgebra.lift A a T : C ⟶ C) ≫ f := by
  induction T using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change f ≫ (r • 𝟙 C') = (r • 𝟙 C) ≫ f
    simp
  | grade1 k => simpa using h k
  | add x y hx hy => simp only [map_add]; change f ≫ (_ + _) = (_ + _) ≫ f; rw [Preadditive.comp_add, Preadditive.add_comp, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul]
    change f ≫ ((FreeAlgebra.lift A a' y : C' ⟶ C') ≫ (FreeAlgebra.lift A a' x : C' ⟶ C')) =
      ((FreeAlgebra.lift A a y : C ⟶ C) ≫ (FreeAlgebra.lift A a x : C ⟶ C)) ≫ f
    rw [← Category.assoc, hy, Category.assoc, hx, Category.assoc]

theorem absent_of_homotopyEquiv {A ι : Type} [Field A] {C C' : ArtinAllFields.OperatorCalculus.Cx A} (f : C ⟶ C') (hf : Sh.IsHomotopyEquivalence f) (a : ι → End C)
    (a' : ι → End C') (h : ∀ k, f ≫ a' k = a k ≫ f) (θ : FreeAlgebra A ι → A) :
    ArtinAllFieldsProofs.EfAuto.Absent C (FreeAlgebra.lift A a) θ → ArtinAllFieldsProofs.EfAuto.Absent C' (FreeAlgebra.lift A a') θ := by
  intro H n
  obtain ⟨T, hT, h0⟩ := H n
  refine ⟨T, hT, ?_⟩
  obtain ⟨e, rfl⟩ := hf
  have h1 : HomologicalComplex.homologyMap (e.inv ≫ e.hom) n = 𝟙 _ := by
    rw [e.homotopyInvHomId.homologyMap_eq, HomologicalComplex.homologyMap_id]
  have h2 := comm_all e.hom a a' h T
  calc HomologicalComplex.homologyMap (FreeAlgebra.lift A a' T : C' ⟶ C') n
      = HomologicalComplex.homologyMap (e.inv ≫ e.hom) n ≫ HomologicalComplex.homologyMap (FreeAlgebra.lift A a' T : C' ⟶ C') n := by
        rw [h1, Category.id_comp]
    _ = HomologicalComplex.homologyMap (e.inv ≫ (e.hom ≫ (FreeAlgebra.lift A a' T : C' ⟶ C'))) n := by
        rw [← HomologicalComplex.homologyMap_comp, Category.assoc]
    _ = HomologicalComplex.homologyMap (e.inv ≫ (FreeAlgebra.lift A a T : C ⟶ C) ≫ e.hom) n := by rw [h2]
    _ = 0 := by
        rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
        rw [h0]; simp

theorem isogeny_patch_map {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* A) (ae : Sh.FactorsThroughGerm x)
    {Y Y' : ∀ i : ArtinAllFields.Pat.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (f : Y ⟶ Y') (u : Sh.StageRingProduct R) (h : ∀ i, Sh.Isog (u i) (f i)) :
    Sh.Isog (x u) ((Sh.patchingFunctor x).map f) := by
  choose g hg using h
  refine ⟨(Sh.patchingFunctor x).map (show Y' ⟶ Y from g), ?_, ?_⟩
  · rw [← Functor.map_comp, ← Sh.patF_map_scalar]
    exact ae.map_htpy (Filter.Eventually.of_forall fun i => (hg i).1)
  · rw [← Functor.map_comp, ← Sh.patF_map_scalar]
    exact ae.map_htpy (Filter.Eventually.of_forall fun i => (hg i).2)

section tensor
open MonoidalCategory ArtinAllFields.Cx Topology
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R]

theorem isMod_mono {T T' : Set (ArtinSoluble.Z.K.Pl K)} {V : Rep.{0} R (ArtinAllFields.Cx.GA K N)} (h : Sh.IsMod T V) (le : T ⊆ T') :
    Sh.IsMod T' V :=
  ⟨h.smooth, h.free, fun g => by rw [← h.at_, part_part, Set.inter_eq_left.2 le, h.at_]⟩

theorem isAt_tensor {T : Set (ArtinSoluble.Z.K.Pl K)} {M V : Rep.{0} R (ArtinAllFields.Cx.GA K N)} (hM : Sh.IsMod T M) (hV : Sh.IsAt T V) :
    Sh.IsAt T (M ⊗ V) := by
  refine ⟨fun z => ?_, fun g => congrArg₂ TensorProduct.map (hM.at_ g) (hV.2 g)⟩
  refine TensorProduct.inductionOn (motive := fun z => ∀ᶠ g in 𝓝 1, TensorProduct.map (M.ρ g) (V.ρ g) z = z) z
    (fun x y => ?_) fun x y a b => ?_
  · filter_upwards [hM.smooth x, hV.1 y] with g a b; first | (rw [TensorProduct.map_tmul, a, b]; done) | simp [a, b]
  · filter_upwards [a, b] with g a b; first | (rw [LinearMap.map_add, a, b]; done) | simp [a, b]

theorem isEx_tensor [Sh.IsSt p R] (X : ArtinAllFields.Cx.Side p K) (T : Set (ArtinSoluble.Z.K.Pl K)) (A : Set (ArtinAllFields.Cx.Pos K))
    (M : Rep.{0} R (ArtinAllFields.Cx.GA K N)) (hM : Sh.IsMod T M) :
    Sh.IsEx T (tensorLeft M ⋙ Sh.chains X T (Sh.idRel N R T) A) := by
  have E : Sh.IsEx T (Sh.chains X T (Sh.idRel N R T) A) := Sh.ExactFreeChains.isEx_id X
  have := E.linear
  have := hM.free
  refine ⟨inferInstance, fun V => E.nonpos (M ⊗ V), fun V hV => E.free (M ⊗ V) (Sh.IsMod.tensor hM hV (by simp)), ?_⟩
  intro U V W f g a b c e i
  exact E.exact (M ◁ f) (M ◁ g) (isAt_tensor hM a) (isAt_tensor hM b) (isAt_tensor hM c)
    (Module.Flat.lTensor_exact (R := R) M (f := f.hom.toLinearMap) (g := g.hom.toLinearMap) e) i

def stageMap {G : Type} [Group G] (M P : Rep.{0} R G) (Y : Sh.RepCochainComplex R G) (f : Y ⟶ Sh.one.obj P) :
    (Sh.onComplexes (tensorLeft M)).obj Y ⟶ Sh.one.obj (M ⊗ P) :=
  (Sh.onComplexes (tensorLeft M)).map f ≫ ((HomologicalComplex.singleMapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ) 0).app P).hom

theorem stageMap_eq {G : Type} [Group G] (M P : Rep.{0} R G) (Y : Sh.RepCochainComplex R G) (f : Y ⟶ Sh.one.obj P) :
    stageMap M P Y f = (Sh.onComplexes (tensorLeft M)).map f ≫
      ((HomologicalComplex.singleMapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ) 0).app P).hom := rfl

theorem tot_comp_map {G : Type} [Group G] (Φ₁ : Rep.{0} R G ⥤ Rep.{0} R G) [Φ₁.Additive]
    (Φ₂ : Rep.{0} R G ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ₂.Additive] {Y Y' : Sh.RepCochainComplex R G} (f : Y ⟶ Y') :
    (Sh.tot (Φ₁ ⋙ Φ₂)).map f = (Sh.tot Φ₂).map ((Sh.onComplexes Φ₁).map f) := rfl

end tensor

theorem patch_map {p N : ℕ} [Fact p.Prime] {K A H : Type} [Group H] [Field K] [NumberField K] [CommRing A]
    {R : ℕ → Type} [∀ j, CommRing (R j)] (X : ArtinAllFields.Cx.Side p K) (S : ℕ → Set (ArtinSoluble.Z.K.Pl K)) (x : Sh.StageRingProduct R →+* A)
    (𝔅 : ∀ i : ArtinAllFields.Pat.StageIndex₂, Set (ArtinAllFields.Cx.GA K N × H × R i.1)) (𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos K))
    {Y Y' : ∀ i : ArtinAllFields.Pat.StageIndex₂, Sh.RepCochainComplex (R i.1) H} (F : Y ⟶ Y') :
    (Sh.patch X S x 𝔅 𝒜).map F = (Sh.patchingFunctor x).map (fun i => (Sh.tot (Sh.chains X (S i.2) (𝔅 i) (𝒜 i.2))).map (F i)) := rfl

end ArtinAllFieldsProofs.EfAuto.S1OffOrdPGen
