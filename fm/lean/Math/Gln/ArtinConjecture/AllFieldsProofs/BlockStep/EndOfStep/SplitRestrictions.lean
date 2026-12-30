import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.SplitKernels
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.PullbackSplitting
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.RestrictionToEnd
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.FreeInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.StageFunctors
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace
open CategoryTheory Limits ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

abbrev discComplexRestriction (𝔡 : Disc C 𝔯 𝔒) (B : Blk n M C.D.K) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (π : Tower M C.D.K 𝔯.R) {𝔈 𝔈' : Set Bool} (h : 𝔈 ⊆ 𝔈') :
    𝔡.cx B y π 𝔈' ⟶ 𝔡.cx B y π 𝔈 := (patchRes _ _ _ _ fun _ => allow_le _ _ h).app _

theorem chainsRestrict_comp {p N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R] (X : Side p K) (S : Set (ArtinSoluble.Z.K.Pl K))
    (𝔅 : Set (GA K N × H × R)) {A A' A'' : Set (Pos K)} (a : A' ⊆ A) (b : A'' ⊆ A') : chainsRestrict X S 𝔅 a ≫ chainsRestrict X S 𝔅 b = chainsRestrict X S 𝔅 (b.trans a) := by
  ext V : 2
  show chMap X S 𝔅 (𝟙 V) a ≫ chMap X S 𝔅 (𝟙 V) b = chMap X S 𝔅 (𝟙 V) (b.trans a)
  rw [← chMap_comp, Category.comp_id]

theorem patchRes_comp {p N : ℕ} {K A H : Type} [Group H] [Field K] [NumberField K] [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] [Fact p.Prime]
    (X : Side p K) (S : ℕ → Set (Pl K)) (x : StageRingProduct R →+* A) (𝔅 : (i : StageIndex₂) → Set (GA K N × H × R i.1)) {𝒜 𝒜' 𝒜'' : ℕ → Set (Pos K)}
    (le : 𝒜' ≤ 𝒜) (le' : 𝒜'' ≤ 𝒜') : patchRes X S x 𝔅 le ≫ patchRes X S x 𝔅 le' = patchRes X S x 𝔅 (le'.trans le) := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app]
  refine ((patchingFunctor x).map_comp _ _).symm.trans (congrArg (patchingFunctor x).map ?_)
  funext i
  show (totMap (chainsRestrict X (S i.2) (𝔅 i) _)).app (V i) ≫ (totMap (chainsRestrict X (S i.2) (𝔅 i) _)).app (V i) = (totMap (chainsRestrict X (S i.2) (𝔅 i) _)).app (V i)
  rw [← NatTrans.comp_app, ← totMap_comp, chainsRestrict_comp]

theorem discRestriction_comp (𝔡 : Disc C 𝔯 𝔒) (B : Blk n M C.D.K) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (π : Tower M C.D.K 𝔯.R) {𝔈 𝔈' 𝔈'' : Set Bool}
    (h : 𝔈 ⊆ 𝔈') (h' : 𝔈' ⊆ 𝔈'') : discComplexRestriction 𝔡 B y π h' ≫ discComplexRestriction 𝔡 B y π h = discComplexRestriction 𝔡 B y π (h.trans h') := by
  exact (NatTrans.comp_app _ _ _).symm.trans (congrArg (fun t => NatTrans.app t (𝔡.test π)) (patchRes_comp _ _ _ _ _ _))


abbrev stageRestriction (𝔡 : Disc C 𝔯 𝔒) (B : Blk n M C.D.K) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (π : Tower M C.D.K 𝔯.R) {𝔈 𝔈' : Set Bool} (h : 𝔈 ⊆ 𝔈') (i : StageIndex₂) :=
  (totMap (chainsRestrict C.D.X (C.D.lev C.S i.2) (parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ (𝔡.w.datum y) i) (up B)) (allow_le (n := n) C.D.X (C.D.lev C.S i.2) h))).app (𝔡.test π i)

theorem discRestriction_f_eq_tensor_stageRestriction (𝔡 : Disc C 𝔯 𝔒) (B : Blk n M C.D.K) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (π : Tower M C.D.K 𝔯.R) {𝔈 𝔈' : Set Bool} (h : 𝔈 ⊆ 𝔈') (k : ℤ) :
    (discComplexRestriction 𝔡 B y π h).f k = (ArtinAllFields.OperatorCalculus.tens (𝔡.g.comp 𝔡.w.rings.x)).F.map (ArtinAllFields.OperatorCalculus.piMod.map fun i => (stageRestriction 𝔡 B y π h i).f k) := rfl

theorem stageRestriction_comp (𝔡 : Disc C 𝔯 𝔒) (B : Blk n M C.D.K) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (π : Tower M C.D.K 𝔯.R) {𝔈 𝔈' 𝔈'' : Set Bool}
    (h : 𝔈 ⊆ 𝔈') (h' : 𝔈' ⊆ 𝔈'') (i : StageIndex₂) : stageRestriction 𝔡 B y π h' i ≫ stageRestriction 𝔡 B y π h i = stageRestriction 𝔡 B y π (h.trans h') i := by
  rw [← NatTrans.comp_app, ← totMap_comp, chainsRestrict_comp]

theorem piMod_splitEpi {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {M N : ∀ i, ModuleCat (R i)} (f : ∀ i, M i ⟶ N i)
    (h : ∀ i, IsSplitEpi (f i)) : IsSplitEpi (ArtinAllFields.OperatorCalculus.piMod.map f) :=
  IsSplitEpi.mk' ⟨ArtinAllFields.OperatorCalculus.piMod.map fun i => (h i).exists_splitEpi.some.section_, by
    ext y; funext i
    have := congrArg (fun g => ModuleCat.Hom.hom g (y i)) (h i).exists_splitEpi.some.id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at this ⊢
    exact this⟩


theorem tot_splitEpi {R : Type} [CommRing R] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {Φ Ψ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Φ.Additive] [Ψ.Additive]
    (T : Φ ⟶ Ψ) (V : CochainComplex 𝒞 ℤ) (n : ℤ) (h : ∀ a b, a + b = n → IsSplitEpi ((T.app (V.X a)).f b)) :
    IsSplitEpi (((totMap T).app V).f n) := by
  classical
  refine IsSplitEpi.mk' ⟨totDesc Ψ n fun a b => if hab : a + b = n then (h a b hab).exists_splitEpi.some.section_ ≫ totOf Φ V a b n else 0, ?_⟩
  refine tot_ext fun a b hab => ?_
  rw [totOf_desc_assoc hab, dif_pos hab, Category.assoc, totOf_totMap, ← Category.assoc, (h a b hab).exists_splitEpi.some.id,
    Category.id_comp, Category.comp_id]

theorem chMap_splitEpi {p N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [IsSt p R] (X : Side p K)
    {T : Set (Pl K)} {𝔅 : Set (GA K N × H × R)} {V : Rep.{0} R H} (off : ∀ b, (part Tᶜ b, 1, 1) ∈ 𝔅) (un : ∀ b ∈ 𝔅, IsUnit b.2.2)
    (fr : Module.Free R (indSub 𝔅 V)) {A A' : Set (Pos K)} (le : A' ⊆ A) (k : ℤ) : IsSplitEpi ((chMap X T 𝔅 (𝟙 V) le).f k) := by
  have := ExactFreeChains.free_chains X (A := A') off un fr k
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ((chMap X T 𝔅 (𝟙 V) le).f k).hom LinearMap.id (PatchedFunctors.res_surjective X 𝔅 le V k)
  exact IsSplitEpi.mk' ⟨ModuleCat.ofHom s, ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun hs x)⟩

theorem parRel_off {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (T : Set (Pl K))
    (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) (b : (Matrix (Fin N) (Fin N) (Af K))ˣ) : (part Tᶜ b, 1, 1) ∈ parRel X T δ B := by
  refine ⟨1, ?_, ?_⟩
  · rw [part_part, Set.inter_compl_self, ArtinAllFields.Cx.Lc.part_empty]
    exact ArtinAllFields.EF.Sh.Par.tri_one
  · simp

theorem parRel_unit {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (T : Set (Pl K))
    (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) : ∀ b ∈ parRel X T δ B, IsUnit b.2.2 := by
  rintro b ⟨t, -, e⟩
  rw [e]
  exact Units.isUnit _

theorem free_test_ind (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (i : StageIndex₂) (a : ℤ) :
    Module.Free (𝔡.w.rings.R i.1) (indSub (parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ (𝔡.w.datum P.y) i) (up P.B)) ((𝔡.test P.π i).X a)) :=
  EndsSplit3X.free_test_ind P 𝔡 i a

theorem isSplitEpi_stageRestriction (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) {𝔈 𝔈' : Set Bool} (h : 𝔈 ⊆ 𝔈') (i : StageIndex₂) (k : ℤ) :
    IsSplitEpi ((stageRestriction 𝔡 P.B P.y P.π h i).f k) := by
  have : IsSt p (𝔡.w.rings.R i.1) := 𝔡.w.st i.1
  exact tot_splitEpi _ _ k fun a b _ => chMap_splitEpi C.D.X (parRel_off C.D.X _ _ _) (parRel_unit C.D.X _ _ _) (free_test_ind P 𝔡 i a) (allow_le (n := n) C.D.X (C.D.lev C.S i.2) h) b


theorem stageRestriction_kernel_bijective (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (b : Bool) (i : StageIndex₂) (k : ℤ) :
    (∀ z, ((stageRestriction 𝔡 P.B P.y P.π (Set.subset_univ {!b}) i).f k).hom z = 0 → ((stageRestriction 𝔡 P.B P.y P.π (Set.subset_univ {b}) i).f k).hom z = 0 → z = 0) ∧
    ∀ w, ((stageRestriction 𝔡 P.B P.y P.π (Set.empty_subset {b}) i).f k).hom w = 0 →
      ∃ z, ((stageRestriction 𝔡 P.B P.y P.π (Set.subset_univ {!b}) i).f k).hom z = 0 ∧ ((stageRestriction 𝔡 P.B P.y P.π (Set.subset_univ {b}) i).f k).hom z = w := by
  have : IsSt p (𝔡.w.rings.R i.1) := 𝔡.w.st i.1
  exact EndsSplit2X.restrictionToEnd_kernel_total (C.D.isLev C.S i.2) P.pos _ (up P.B) P.B.le (𝔡.test P.π i)
    (fun h a c => chMap_splitEpi C.D.X (parRel_off C.D.X _ _ _) (parRel_unit C.D.X _ _ _) (free_test_ind P 𝔡 i a)
      (allow_le (n := n) C.D.X (C.D.lev C.S i.2) h) c) b k

theorem isSplitEpi_discRestriction (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) {𝔈 𝔈' : Set Bool} (h : 𝔈 ⊆ 𝔈') (k : ℤ) :
    IsSplitEpi ((discComplexRestriction 𝔡 P.B P.y P.π h).f k) := by
  have := piMod_splitEpi _ fun i => isSplitEpi_stageRestriction P 𝔡 h i k
  exact (inferInstance : IsSplitEpi ((ArtinAllFields.OperatorCalculus.tens (𝔡.g.comp 𝔡.w.rings.x)).F.map (ArtinAllFields.OperatorCalculus.piMod.map fun i => (stageRestriction 𝔡 P.B P.y P.π h i).f k)))

theorem discRestriction_kernel_bijective (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (b : Bool) (k : ℤ) :
    (∀ z, ((discComplexRestriction 𝔡 P.B P.y P.π (Set.subset_univ {!b})).f k).hom z = 0 → ((discComplexRestriction 𝔡 P.B P.y P.π (Set.subset_univ {b})).f k).hom z = 0 → z = 0) ∧
    ∀ w, ((discComplexRestriction 𝔡 P.B P.y P.π (Set.empty_subset {b})).f k).hom w = 0 →
      ∃ z, ((discComplexRestriction 𝔡 P.B P.y P.π (Set.subset_univ {!b})).f k).hom z = 0 ∧ ((discComplexRestriction 𝔡 P.B P.y P.π (Set.subset_univ {b})).f k).hom z = w := by
  have sq : ∀ i z, ((stageRestriction 𝔡 P.B P.y P.π (Set.empty_subset {b}) i).f k).hom (((stageRestriction 𝔡 P.B P.y P.π (Set.subset_univ {b}) i).f k).hom z) =
      ((stageRestriction 𝔡 P.B P.y P.π (Set.empty_subset {!b}) i).f k).hom (((stageRestriction 𝔡 P.B P.y P.π (Set.subset_univ {!b}) i).f k).hom z) := fun i z => by
    have e₁ := congrArg (fun f => (f.f k).hom z) (stageRestriction_comp 𝔡 P.B P.y P.π (Set.empty_subset {b}) (Set.subset_univ {b}) i)
    have e₂ := congrArg (fun f => (f.f k).hom z) (stageRestriction_comp 𝔡 P.B P.y P.π (Set.empty_subset {!b}) (Set.subset_univ {!b}) i)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
    rw [e₁, e₂]
  have d := fun i => Classical.choice (kernelSplittingData_of ((stageRestriction 𝔡 P.B P.y P.π (Set.subset_univ {!b}) i).f k) ((stageRestriction 𝔡 P.B P.y P.π (Set.subset_univ {b}) i).f k)
    ((stageRestriction 𝔡 P.B P.y P.π (Set.empty_subset {b}) i).f k) ((stageRestriction 𝔡 P.B P.y P.π (Set.empty_subset {!b}) i).f k) (fun z => by rw [sq])
    (isSplitEpi_stageRestriction P 𝔡 _ i k) (isSplitEpi_stageRestriction P 𝔡 _ i k) (stageRestriction_kernel_bijective P 𝔡 b i k).1 (stageRestriction_kernel_bijective P 𝔡 b i k).2)
  have D := (KernelSplittingData.pi d).map (ArtinAllFields.OperatorCalculus.tens (𝔡.g.comp 𝔡.w.rings.x)).F
  exact ⟨fun z => D.inj z, fun w => D.surj w⟩

end ArtinAllFieldsProofs.DiscComplexOpenFace
