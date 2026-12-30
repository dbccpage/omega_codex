import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ConstantSheafRestriction
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteEtaleTrace
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.CoefficientChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Product
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.DegreeZero
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteLevel
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem exists_acyclic_constant_pullback_arrow {T : SmallScheme₂} (a : T ⟶ X) (M : ModuleCat.{0} Λ) : ∃ ε : DerivedArrowOver (𝟙 T) 0 ((singleTerm₂ Λ T).obj ((cst Λ T).obj M))
    ((derivedEtalePullback Λ a).obj ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))), ε.comp (DerivedArrowOver.cartesianArrow a _) a 0 = DerivedArrowOver.cst a M ∧ ε.Acyc := by
  obtain ⟨ε, hε⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))).bij (𝟙 T) a (by simp) 0 0 rfl _).2
    (DerivedArrowOver.cst a M)
  refine ⟨ε, hε, ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ε).2 ?_).acyc⟩
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hε ▸ DerivedArrowOver.cst_isCartesianOfDegree M) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
theorem exists_pull_eq_of_act_res {T T' : SmallScheme₂} (b : T' ⟶ T) (a : T ⟶ X) (a' : T' ⟶ X) (hw : b ≫ a = a') (M : ModuleCat.{0} Λ) (n : ℕ)
    (y' : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) a n) (x : ConstantSheafCohomology T' M n) {ε : DerivedArrowOver (𝟙 T') 0 _ _}
    (hε : ε.comp (DerivedArrowOver.cartesianArrow a' _) a' 0 = DerivedArrowOver.cst a' M) (hx : ε.act (y'.res b a' hw) n = extCohomologyEquiv _ M n x) :
    ∃ y : ConstantSheafCohomology T M n, ConstantSheafCohomology.pull b M n y = x := by
  obtain ⟨η, hη, -⟩ := exists_acyclic_constant_pullback_arrow a M
  refine ⟨(extCohomologyEquiv _ M n).symm (η.act y' n), (extCohomologyEquiv _ M n).injective ?_⟩
  rw [extCohomologyEquiv_pull, LinearEquiv.apply_symm_apply, ← hx, PullbackHypercohomologyAlong.res,
    DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add _) (zero_add _) (add_zero 0),
    DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (add_zero 0)]
  congr 1
  apply ((DerivedArrowOver.cart_isCartesianOfDegree a _).bij b a' hw 0 0 rfl _).1
  show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
  rw [DerivedArrowOver.comp_assoc _ _ _ _ (Category.id_comp _) _ _ (add_zero 0), hη,
    DerivedArrowOver.comp_assoc _ _ _ _ hw _ _ (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, hε, DerivedArrowOver.cst_comp]
theorem ConstantSheafCohomology.lim_surj {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over X) (c : Cone F) (hc : IsLimit c)
    [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left] (M : ModuleCat.{0} Λ) (n : ℕ)
    (x : ConstantSheafCohomology c.pt.left M n) : ∃ (i : I) (y : ConstantSheafCohomology (F.obj i).left M n),
      ConstantSheafCohomology.pull (show c.pt.left ⟶ _ from (c.π.app i).left) M n y = x := by
  obtain ⟨ε, hε, aε⟩ := exists_acyclic_constant_pullback_arrow c.pt.hom M
  obtain ⟨x', hx'⟩ := (aε n n (zero_add _)).2 (extCohomologyEquiv _ M n x)
  obtain ⟨i, y', hy'⟩ := EtaleCohomologyTheory.lim_surj F c hc _ (bounded_single₂ _) n x'
  exact ⟨i, exists_pull_eq_of_act_res (show c.pt.left ⟶ _ from (c.π.app i).left) (F.obj i).hom c.pt.hom (Over.w (c.π.app i)) M n y' x hε
    ((congrArg (fun z => ε.act z n) hy').trans hx')⟩
section field
variable (k K : Type) [Field k] [Field K] [Algebra k K]
abbrev FinExt : Type := {E : IntermediateField k K // FiniteDimensional k E}
instance : Nonempty (FinExt k K) := ⟨⟨⊥, inferInstance⟩⟩
instance : IsDirectedOrder (FinExt k K) := ⟨fun a b => ⟨⟨a.1 ⊔ b.1, by
  have := a.2; have := b.2; infer_instance⟩, show a.1 ≤ a.1 ⊔ b.1 from le_sup_left,
    show b.1 ≤ a.1 ⊔ b.1 from le_sup_right⟩⟩
def finExtF : FinExt k K ⥤ CommRingCat.{0} where
  obj E := .of E.1
  map {E E'} h := CommRingCat.ofHom (IntermediateField.inclusion (show E.1 ≤ E'.1 from leOfHom h)).toRingHom
def finExtC : Cocone (finExtF k K) where
  pt := .of K
  ι := { app E := CommRingCat.ofHom (algebraMap E.1 K) }
def finExtColim [Algebra.IsAlgebraic k K] : IsColimit (finExtC k K) :=
  haveI := reflectsColimit_of_reflectsIsomorphisms (finExtF k K) (forget CommRingCat)
  isColimitOfReflects (forget CommRingCat) (Types.FilteredColimit.isColimitOf' _ _
    (fun x : K => ⟨⟨IntermediateField.adjoin k {x}, IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral x)⟩, ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩, rfl⟩)
    (fun i x y h => ⟨i, 𝟙 i, by
      have : x = y := Subtype.ext h
      rw [this]⟩))
def finExtO : (FinExt k K)ᵒᵖ ⥤ Over (Sp k) where
  obj E := Over.mk (specMapOfRingHom₂ (algebraMap k E.unop.1))
  map h := Over.homMk (Spec.map ((finExtF k K).map h.unop)) (Spec.map_comp _ _).symm
  map_id _ := Over.OverMorphism.ext (Spec.map_id _)
  map_comp a b := Over.OverMorphism.ext (Spec.map_comp ((finExtF k K).map b.unop) ((finExtF k K).map a.unop))
def finExtCone : Cone (finExtO k K) where
  pt := Over.mk (specMapOfRingHom₂ (algebraMap k K))
  π := { app E := Over.homMk (specMapOfRingHom₂ (algebraMap E.unop.1 K)) (Spec.map_comp _ _).symm
         naturality E _ h := Over.OverMorphism.ext ((Category.id_comp _).trans
          (Spec.map_comp ((finExtF k K).map h.unop) (CommRingCat.ofHom (algebraMap E.unop.1 K)))) }
def finExtLim [Algebra.IsAlgebraic k K] : IsLimit (finExtCone k K) :=
  haveI := IsCofiltered.isConnected (FinExt k K)ᵒᵖ
  isLimitOfReflects (Over.forget _) (isLimitOfPreserves Scheme.Spec (finExtColim k K).op)
variable {k K}
theorem ConstantSheafCohomology.descend [Algebra.IsAlgebraic k K] [IsQuasiCompactSeparated X] (f : X ⟶ Sp k) (M : ModuleCat.{0} Λ) (n : ℕ)
    (x : ConstantSheafCohomology (pullback f (specMapOfRingHom₂ (algebraMap k K))) M n) : ∃ (E : FinExt k K) (T : SmallScheme₂)
      (π : pullback f (specMapOfRingHom₂ (algebraMap k K)) ⟶ T) (y : ConstantSheafCohomology T M n), ConstantSheafCohomology.pull π M n y = x ∧
      ∀ {S : SmallScheme₂} (a b : S ⟶ pullback f (specMapOfRingHom₂ (algebraMap k K))), a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _ →
        a ≫ pullback.snd _ _ ≫ specMapOfRingHom₂ (algebraMap E.1 K) = b ≫ pullback.snd _ _ ≫ specMapOfRingHom₂ (algebraMap E.1 K) →
        a ≫ π = b ≫ π := by
  have h0 : ∀ E : FinExt k K, IsAffineHom (pullback.snd (specMapOfRingHom₂ (algebraMap k E.1)) f) := fun E =>
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
      (inferInstanceAs (IsAffineHom (specMapOfRingHom₂ (algebraMap k E.1))))
  have h1 : ∀ i, IsQuasiCompactSeparated ((finExtO k K ⋙ Over.pullback f).obj i).left := fun i =>
    haveI := h0 i.unop
    show IsQuasiCompactSeparated (pullback (specMapOfRingHom₂ (algebraMap k i.unop.1)) f) from IsQuasiCompactSeparated.of_hom (pullback.snd (specMapOfRingHom₂ (algebraMap k i.unop.1)) f)
  have h2 : ∀ {i j} (a : i ⟶ j), IsAffineHom ((finExtO k K ⋙ Over.pullback f).map a).left := by
    intro i j a
    have := h0 j.unop
    have e : ((finExtO k K ⋙ Over.pullback f).map a).left ≫ pullback.snd (specMapOfRingHom₂ (algebraMap k j.unop.1)) f =
      pullback.snd (specMapOfRingHom₂ (algebraMap k i.unop.1)) f := Over.w _
    have : IsAffineHom (((finExtO k K ⋙ Over.pullback f).map a).left ≫
      pullback.snd (specMapOfRingHom₂ (algebraMap k j.unop.1)) f) := e ▸ h0 i.unop
    exact @IsAffineHom.of_comp _ _ _ _ (pullback.snd (specMapOfRingHom₂ (algebraMap k j.unop.1)) f) this
      (inferInstanceAs (IsSeparated (pullback.snd (specMapOfRingHom₂ (algebraMap k j.unop.1)) f)))
  obtain ⟨E, y, hy⟩ := ConstantSheafCohomology.lim_surj (finExtO k K ⋙ Over.pullback f) _
    (isLimitOfPreserves (Over.pullback f) (finExtLim k K)) M n
    (ConstantSheafCohomology.pull (pullbackSymmetry (specMapOfRingHom₂ (algebraMap k K)) f).hom M n x)
  obtain ⟨y, π, hπ, p₁, p₂⟩ : ∃ (y : ConstantSheafCohomology (pullback (specMapOfRingHom₂ (algebraMap k E.unop.1)) f) M n)
      (π : pullback (specMapOfRingHom₂ (algebraMap k K)) f ⟶ pullback (specMapOfRingHom₂ (algebraMap k E.unop.1)) f), ConstantSheafCohomology.pull π M n y = ConstantSheafCohomology.pull (pullbackSymmetry (specMapOfRingHom₂ (algebraMap k K)) f).hom M n x ∧
      π ≫ pullback.fst _ _ = pullback.fst _ _ ≫ specMapOfRingHom₂ (algebraMap E.unop.1 K) ∧
      π ≫ pullback.snd _ _ = pullback.snd _ _ :=
    ⟨y, _, hy, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  refine ⟨E.unop, _, (pullbackSymmetry _ f).inv ≫ π, y, ?_, ?_⟩
  · rw [ConstantSheafCohomology.pull_comp, LinearMap.comp_apply, hπ, ← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, Iso.inv_hom_id, ConstantSheafCohomology.pull_id]
    rfl
  · intro S a b h₁ h₂
    apply pullback.hom_ext
    · simpa [p₁] using h₂
    · simpa [p₂] using h₁
end field
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
variable (l : ℕ) [Fact l.Prime] {X Y : SmallScheme₂}
variable {l}
theorem cmp_pull (f : X ⟶ Y) (n i : ℕ) (z : ZModSheafCohomology l Y n i) :
    cmp X n i (ConstantSheafCohomology.pull f _ i z) = ConstantSheafCohomology.pull f _ i (cmp Y n i z) := (zmodPowRestrictScalars l n).chg_pull f i z
theorem cmp_symm_pull (f : X ⟶ Y) (n i : ℕ) (x : TorsionEtaleCohomology l Y n i) :
    (cmp X n i).symm (ConstantSheafCohomology.pull f _ i x) = ConstantSheafCohomology.pull f _ i ((cmp Y n i).symm x) := by
  apply (cmp X n i).injective
  rw [cmp_pull, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
theorem cmp_tr₂ (c : X ⟶ Y) [IsFinite c] [Etale c] (n i : ℕ) (z : ZModSheafCohomology l X n i) :
    cmp Y n i (ConstantSheafCohomology.tr c _ i z) = ConstantSheafCohomology.tr c _ i (cmp X n i z) := (zmodPowRestrictScalars l n).chg_tr c (exists_isTrSh_one c) i z
theorem symm_tr (c : X ⟶ Y) [IsFinite c] [Etale c] (n i : ℕ) (x : TorsionEtaleCohomology l X n i) :
    (cmp Y n i).symm (ConstantSheafCohomology.tr c _ i x) = ConstantSheafCohomology.tr c _ i ((cmp X n i).symm x) := by
  apply (cmp Y n i).injective
  rw [cmp_tr₂, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
theorem pull_mulN (f : X ⟶ Y) {n i j k : ℕ} (h : i + j = k) (x : TorsionEtaleCohomology l Y n i) (y : TorsionEtaleCohomology l Y n j) :
    ConstantSheafCohomology.pull f _ k (mulN k h x y) = mulN k h (ConstantSheafCohomology.pull f _ i x) (ConstantSheafCohomology.pull f _ j y) := by
  rw [mulN_def, mulN_def, ← cmp_pull, ConstantSheafCohomology.pull_mul, cmp_symm_pull, cmp_symm_pull]
theorem mulN_comm {n i j k : ℕ} (h : i + j = k) (x : TorsionEtaleCohomology l X n i) (y : TorsionEtaleCohomology l X n j) :
    mulN k h x y = ((-1 : ℤ_[l]) ^ (i * j)) • mulN k (by omega) y x := by
  rw [mulN_def, mulN_def, ConstantSheafCohomology.mul_comm h, ← cmp_toZModPow_smul, map_pow, map_neg, map_one]
theorem mulN_eq_comp {n j : ℕ} (y : TorsionEtaleCohomology l X n j) : ∃ y' : Ext ((cst ℤ_[l] X).obj (Zn l n)) ((cst ℤ_[l] X).obj (Zn l n)) j,
    ∀ (i k : ℕ) (h : i + j = k) (x : TorsionEtaleCohomology l X n i), mulN k h x y = x.comp y' h :=
  ⟨(zmodPowRestrictScalars l n).ext (zmodPowRestrictScalars l n) ((cmp X n j).symm y), fun i k h x => by
    rw [mulN_def]; unfold cmp; rw [RestrictScalarsIdentification.chg_comp, AddEquiv.apply_symm_apply]⟩
theorem exists_traceMap_finiteEtale_zmod (c : X ⟶ Y) [IsFinite c] [Etale c] (n : ℕ) : ∃ τ, IsTrSh c (Zn l n) τ :=
  (zmodPowRestrictScalars l n).isTrSh c (exists_isTrSh_one c)
theorem mulN_tr (c : X ⟶ Y) [IsFinite c] [Etale c] {n i j k : ℕ} (h : i + j = k) (x : TorsionEtaleCohomology l Y n i) (y : TorsionEtaleCohomology l X n j) :
    mulN k h x (ConstantSheafCohomology.tr c _ j y) = ConstantSheafCohomology.tr c _ k (mulN k h (ConstantSheafCohomology.pull c _ i x) y) := by
  rw [mulN_def, mulN_def, symm_tr, ConstantSheafCohomology.mul_tr, cmp_tr₂, cmp_symm_pull]
theorem tr_mulN (c : X ⟶ Y) [IsFinite c] [Etale c] {n i j k : ℕ} (h : i + j = k) (x : TorsionEtaleCohomology l X n i) (y : TorsionEtaleCohomology l Y n j) :
    mulN k h (ConstantSheafCohomology.tr c _ i x) y = ConstantSheafCohomology.tr c _ k (mulN k h x (ConstantSheafCohomology.pull c _ j y)) := by
  rw [mulN_comm h, mulN_tr, mulN_comm (by omega : j + i = k) (ConstantSheafCohomology.pull c _ j y) x, map_smul, smul_smul]
  have : ((-1 : ℤ_[l]) ^ (i * j)) * (-1) ^ (j * i) = 1 := by
    rw [Nat.mul_comm j i, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [this, one_smul]
theorem IntegralAdicCohomology.pull_apply (f : X ⟶ Y) (i n : ℕ) (x : IntegralAdicCohomology l Y i) :
    ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull f (Zn l n) i) x).1 n = ConstantSheafCohomology.pull f (Zn l n) i (x.1 n) := by
  have hc : ∀ n m (h : m ≤ n) (x : TorsionEtaleCohomology l Y n i), red X h i (ConstantSheafCohomology.pull f (Zn l n) i x) = ConstantSheafCohomology.pull f (Zn l m) i (red Y h i x) :=
    fun n m h x => (ConstantSheafCohomology.pull_map f (Zn.r h) i x).symm
  unfold IntegralAdicCohomology.map
  split_ifs with hh
  · rfl
  · exact absurd hc hh
theorem IntegralAdicCohomology.tr_apply (c : X ⟶ Y) [IsFinite c] [Etale c] (i n : ℕ) (x : IntegralAdicCohomology l X i) :
    ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) i) x).1 n = ConstantSheafCohomology.tr c (Zn l n) i (x.1 n) := by
  have hc : ∀ n m (h : m ≤ n) (x : TorsionEtaleCohomology l X n i), red Y h i (ConstantSheafCohomology.tr c (Zn l n) i x) = ConstantSheafCohomology.tr c (Zn l m) i (red X h i x) :=
    fun n m h x => (ConstantSheafCohomology.tr_map c (exists_traceMap_finiteEtale_zmod c n) (exists_traceMap_finiteEtale_zmod c m) (Zn.r h) i x).symm
  unfold IntegralAdicCohomology.map
  split_ifs with hh
  · rfl
  · exact absurd hc hh
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]
theorem qs_of_sp_structureMap {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} {d : ℕ} (h : UnitarySimilitudeShimura.SP d f) : IsQuasiCompactSeparated X :=
  haveI := IsProj.isProper (show IsProj f from h.2)
  IsQuasiCompactSeparated.of_hom f
theorem gal_fix {k : Fld} {g : G} (hg : g ∈ Gal k) : (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb :=
  RingHom.ext fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg a.1 a.2
theorem galMap_fst {R A : Type} [CommRing R] [CommRing A] {X : SmallScheme₂} (f : X ⟶ Sp R) (φ : R →+* A) (σ : A →+* A)
    (h : σ.comp φ = φ) : UnitarySimilitudeShimura.galMap f φ σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [UnitarySimilitudeShimura.galMap, dif_pos h]; exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
theorem galMap_snd {R A : Type} [CommRing R] [CommRing A] {X : SmallScheme₂} (f : X ⟶ Sp R) (φ : R →+* A) (σ : A →+* A)
    (h : σ.comp φ = φ) : UnitarySimilitudeShimura.galMap f φ σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specMapOfRingHom₂ σ := by
  rw [UnitarySimilitudeShimura.galMap, dif_pos h]; exact pullback.lift_snd _ _ _
theorem spm_comp_spm_eq_spm_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f = specMapOfRingHom₂ (g.comp f) := (Spec.map_comp _ _).symm
theorem spm_comp_algebraMap_eq_of_mem_fixingSubgroup {k : Fld} {E : IntermediateField k Qb} {g g' : G}
    (he : g⁻¹ * g' ∈ (E.restrictScalars ℚ).fixingSubgroup) :
    specMapOfRingHom₂ (g' : Qb →+* Qb) ≫ specMapOfRingHom₂ (algebraMap E Qb) = specMapOfRingHom₂ (g : Qb →+* Qb) ≫ specMapOfRingHom₂ (algebraMap E Qb) := by
  have key : (g' : Qb →+* Qb).comp (algebraMap E Qb) = (g : Qb →+* Qb).comp (algebraMap E Qb) := by
    ext a
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 he a.1 a.2
    simpa using congrArg g this
  rw [spm_comp_spm_eq_spm_comp, spm_comp_spm_eq_spm_comp, key]
theorem wd_locConst {Λ : Type} [CommRing Λ] (k : Fld) [FiniteDimensional ℚ k] {X : SmallScheme₂} [IsQuasiCompactSeparated X] (f : X ⟶ UnitarySimilitudeShimura.Sp k)
    (M : ModuleCat.{0} Λ) (i : ℕ) (x : ConstantSheafCohomology (UnitarySimilitudeShimura.bc f (algebraMap k Qb)) M i) (g : G) (hg : g ∈ Gal k) :
    ∀ᶠ g' : G in nhdsWithin g (Gal k : Set G), ConstantSheafCohomology.pull (UnitarySimilitudeShimura.galMap f (algebraMap k Qb) (g' : Qb →+* Qb)) M i x =
      ConstantSheafCohomology.pull (UnitarySimilitudeShimura.galMap f (algebraMap k Qb) (g : Qb →+* Qb)) M i x := by
  obtain ⟨E, T, π, y, rfl, hπ⟩ := ConstantSheafCohomology.descend (K := Qb) f M i x
  have := E.2
  have : FiniteDimensional ℚ (E.1.restrictScalars ℚ) := Module.Finite.trans (R := ℚ) k E.1
  have ho : IsOpen {g' : G | g⁻¹ * g' ∈ (E.1.restrictScalars ℚ).fixingSubgroup} :=
    (E.1.restrictScalars ℚ).fixingSubgroup_isOpen.preimage (continuous_const_mul _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (x := g) (by
    rw [Set.mem_ofPred_eq, inv_mul_cancel]; exact one_mem _))] with g' hg' he
  have e := hπ (UnitarySimilitudeShimura.galMap f (algebraMap k Qb) (g' : Qb →+* Qb)) (UnitarySimilitudeShimura.galMap f (algebraMap k Qb) (g : Qb →+* Qb))
    ((galMap_fst _ _ _ (gal_fix hg')).trans (galMap_fst _ _ _ (gal_fix hg)).symm) (by
      rw [← Category.assoc, ← Category.assoc, galMap_snd _ _ _ (gal_fix hg), galMap_snd _ _ _ (gal_fix hg'),
        Category.assoc, Category.assoc, spm_comp_algebraMap_eq_of_mem_fixingSubgroup he])
  exact (LinearMap.congr_fun (ConstantSheafCohomology.pull_comp _ π i) y).symm.trans
    ((congrArg (fun a => ConstantSheafCohomology.pull a M i y) e).trans (LinearMap.congr_fun (ConstantSheafCohomology.pull_comp _ π i) y))
theorem W_cont (k : Fld) [FiniteDimensional ℚ k] {X : SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp k) (d i : ℕ) (hf : UnitarySimilitudeShimura.SP d f)
    (x : (W l).H (UnitarySimilitudeShimura.bc f (algebraMap k Qb)) i) (u : Module.Dual ℚ_[l] ((W l).H (UnitarySimilitudeShimura.bc f (algebraMap k Qb)) i)) :
    ContinuousOn (fun g => u ((W l).gal f (algebraMap k Qb) i g x)) (Gal k) := by
  have := qs_of_sp_structureMap hf
  have fin : AllFin l (UnitarySimilitudeShimura.bc f (algebraMap k Qb)) := allFin_of_smoothProper (sp_pullback_snd_spm hf (algebraMap k Qb))
  refine wd_cont (Gal k : Set G) (fun g : G => UnitarySimilitudeShimura.galMap f (algebraMap k Qb) (g : Qb →+* Qb))
    (fin.cont i _ _ fun x n g hg => ?_) x u
  filter_upwards [wd_locConst k f (Zn l n) i (x.1 n) g hg] with g' h
  exact (IntegralAdicCohomology.pull_apply _ _ _ _).trans (h.trans (IntegralAdicCohomology.pull_apply _ _ _ _).symm)
end EtaleCohomologyTheory
end
end
