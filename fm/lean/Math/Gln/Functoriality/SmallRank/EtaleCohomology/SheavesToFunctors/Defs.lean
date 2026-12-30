import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime]

abbrev TestRingInvertP (c : PerfectTestObject p) : Type := Localization.Away (p : c.A)
def oP (c : PerfectTestObject p) : Localization.Away (p : PadicComplexIntegers₃ p) →+* TestRingInvertP c :=
  IsLocalization.Away.lift (p : PadicComplexIntegers₃ p) (g := (algebraMap c.A (TestRingInvertP c)).comp c.o)
    (by rw [RingHom.comp_apply, map_natCast]; exact IsLocalization.Away.algebraMap_isUnit (p : c.A))
theorem awayStructureMap_algebraMap (c : PerfectTestObject p) (a : PadicComplexIntegers₃ p) : oP c (algebraMap _ _ a) = algebraMap _ _ (c.o a) :=
  IsLocalization.Away.lift_eq _ _ _
def gP {c c' : PerfectTestObject p} (a : c ⟶ c') : TestRingInvertP c →+* TestRingInvertP c' :=
  IsLocalization.Away.lift (p : c.A) (g := (algebraMap c'.A (TestRingInvertP c')).comp a.g)
    (by rw [RingHom.comp_apply, map_natCast]; exact IsLocalization.Away.algebraMap_isUnit (p : c'.A))
theorem awayTransitionMap_algebraMap {c c' : PerfectTestObject p} (a : c ⟶ c') (x : c.A) : gP a (algebraMap _ _ x) = algebraMap _ _ (a.g x) :=
  IsLocalization.Away.lift_eq _ _ _
theorem gP_comp_oP {c c' : PerfectTestObject p} (a : c ⟶ c') : (gP a).comp (oP c) = oP c' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : PadicComplexIntegers₃ p))
  ext x
  simp only [RingHom.comp_apply, awayStructureMap_algebraMap, awayTransitionMap_algebraMap]
  exact congrArg _ (RingHom.congr_fun (PerfectTestObject.Hom.ho a) x)
theorem gP_map_id (c : PerfectTestObject p) : gP (𝟙 c) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : c.A))
  ext x; exact awayTransitionMap_algebraMap _ x
theorem gP_map_comp {c c' c'' : PerfectTestObject p} (a : c ⟶ c') (b : c' ⟶ c'') : gP (a ≫ b) = (gP b).comp (gP a) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : c.A))
  ext x; simp only [RingHom.comp_apply, awayTransitionMap_algebraMap]; rfl

variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀}
  {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω}
variable (ι φ₀) in
structure Emb where
  j : Ω →+* Localization.Away (p : PadicComplexIntegers₃ p)
  h : j.comp φ₀ = (algebraMap _ _).comp ι
variable (f) in
abbrev GeometricFibre₂ (φ₀ : R₀ →+* Ω) : Scheme.{0} := UnitarySimilitudeShimura.bc f φ₀
variable (J : Emb ι φ₀)
theorem y_ring (c : TestObjectOverScheme ι f) : (algebraMap c.1.A (TestRingInvertP c.1)).comp (c.1.o.comp ι) =
    ((oP c.1).comp J.j).comp φ₀ := by
  rw [RingHom.comp_assoc, J.h, ← RingHom.comp_assoc]
  ext x; exact (awayStructureMap_algebraMap c.1 (ι x)).symm
theorem y_cond (c : TestObjectOverScheme ι f) : (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap c.1.A (TestRingInvertP c.1)) ≫ c.2.1) ≫ f =
    UnitarySimilitudeShimura.spectrumMap₂ ((oP c.1).comp J.j) ≫ UnitarySimilitudeShimura.spectrumMap₂ φ₀ := by
  rw [Category.assoc, c.2.2]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, y_ring J c]
def y (c : TestObjectOverScheme ι f) : UnitarySimilitudeShimura.Sp (TestRingInvertP c.1) ⟶ GeometricFibre₂ f φ₀ :=
  pullback.lift (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap c.1.A (TestRingInvertP c.1)) ≫ c.2.1) (UnitarySimilitudeShimura.spectrumMap₂ ((oP c.1).comp J.j)) (y_cond J c)
theorem y_map {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') : UnitarySimilitudeShimura.spectrumMap₂ (gP a.1) ≫ (y J c : UnitarySimilitudeShimura.Sp (TestRingInvertP c.1) ⟶ GeometricFibre₂ f φ₀) = y J c' := by
  have h : c'.2.1 = Spec.map (CommRingCat.ofHom a.1.g) ≫ c.2.1 :=
    (congrArg Subtype.val a.2).symm.trans (pt_map ι f a.1 c.2)
  apply pullback.hom_ext
  · simp only [y, Category.assoc, pullback.lift_fst]
    rw [h, ← Category.assoc, ← Category.assoc]
    congr 1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x; exact awayTransitionMap_algebraMap a.1 x
  · simp only [y, Category.assoc, pullback.lift_snd]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, gP_comp_oP]

def fb (c : TestObjectOverScheme ι f) : (GeometricFibre₂ f φ₀).Etale ⥤ Type 1 :=
  Scheme.Etale.forget _ ⋙ coyoneda.obj (op (Over.mk (y J c))) ⋙ uliftFunctor.{1}
instance (c : TestObjectOverScheme ι f) : PreservesFiniteLimits (fb J c) := by
  unfold fb; infer_instance
instance (c : TestObjectOverScheme ι f) : IsCofiltered (fb J c).Elements := Functor.isCofiltered_elements _
def pnt (c : TestObjectOverScheme ι f) : GrothendieckTopology.Point.{1} (⊥ : GrothendieckTopology (GeometricFibre₂ f φ₀).Etale) where
  fiber := fb J c
  initiallySmall := by
    have : EssentiallySmall.{1} (fb J c).Elements := essentiallySmall_of_small_of_locallySmall _
    exact initiallySmall_of_essentiallySmall _
  jointly_surjective R hR x := by
    rw [GrothendieckTopology.bot_covering] at hR
    exact ⟨_, 𝟙 _, by rw [hR]; trivial, x, by simp⟩
def yHom {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') : Over.mk (y J c') ⟶ Over.mk (y J c) :=
  Over.homMk (UnitarySimilitudeShimura.spectrumMap₂ (gP a.1)) (y_map J a)
def pHom {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') : pnt J c' ⟶ pnt J c :=
  ⟨Functor.whiskerLeft (Scheme.Etale.forget (GeometricFibre₂ f φ₀))
    (Functor.whiskerRight (coyoneda.map (yHom J a).op : coyoneda.obj (op (Over.mk (y J c))) ⟶
      coyoneda.obj (op (Over.mk (y J c')))) CategoryTheory.uliftFunctor.{1, 0})⟩
theorem pHom_id (c : TestObjectOverScheme ι f) : pHom J (𝟙 c) = 𝟙 _ := by
  apply GrothendieckTopology.Point.hom_ext
  ext U ⟨s⟩
  apply ULift.ext
  apply Over.OverMorphism.ext
  change UnitarySimilitudeShimura.spectrumMap₂ (gP (𝟙 c.1)) ≫ s.left = s.left
  rw [gP_map_id c.1]
  show Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ _ = _
  rw [show CommRingCat.ofHom (RingHom.id (TestRingInvertP c.1)) = 𝟙 _ from rfl, Spec.map_id, Category.id_comp]
theorem pHom_comp {c c' c'' : TestObjectOverScheme ι f} (a : c ⟶ c') (b : c' ⟶ c'') :
    pHom J (a ≫ b) = pHom J b ≫ pHom J a := by
  apply GrothendieckTopology.Point.hom_ext
  ext U ⟨s⟩
  apply ULift.ext
  apply Over.OverMorphism.ext
  change UnitarySimilitudeShimura.spectrumMap₂ (gP (a.1 ≫ b.1)) ≫ s.left = UnitarySimilitudeShimura.spectrumMap₂ (gP b.1) ≫ UnitarySimilitudeShimura.spectrumMap₂ (gP a.1) ≫ s.left
  rw [gP_map_comp]
  change Spec.map (CommRingCat.ofHom ((gP b.1).comp (gP a.1))) ≫ _ = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
variable (Λ : Type) [CommRing Λ]
abbrev toAb : ModuleCat.{0} Λ ⥤ AddCommGrpCat.{1} :=
  forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1}
variable (f) in
def SheafValueAtTestObject : TestObjectOverScheme ι f ⥤ (EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀) ⥤ AddCommGrpCat.{1}) where
  obj c := (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (toAb Λ)) ⋙ (pnt J c).presheafFiber
  map a := Functor.whiskerLeft (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (toAb Λ))
    (pHom J a).presheafFiber
  map_id c := by rw [pHom_id]; ext F; simp
  map_comp a b := by rw [pHom_comp]; ext F; simp
variable (f) in
def Phi : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀) ⥤ Fab (TestObjectOverScheme ι f) := (SheafValueAtTestObject f J Λ).flip
def cls {c : TestObjectOverScheme ι f} (F : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) :
    (toAb Λ).obj (F.obj.obj (op U)) ⟶ ((Phi f J Λ).obj F).obj c :=
  (pnt J c).toPresheafFiber U s (F.obj ⋙ toAb Λ)

section St
variable (p) in
def ZModPowModule (n : ℕ) : ModuleCat.{0} ℤ_[p] :=
  letI : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra
  ModuleCat.of ℤ_[p] (ZMod (p ^ n))
def ZModPowModule.r {n m : ℕ} (h : m ≤ n) : ZModPowModule p n ⟶ ZModPowModule p m :=
  letI : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra
  letI : Algebra ℤ_[p] (ZMod (p ^ m)) := (PadicInt.toZModPow m).toAlgebra
  ModuleCat.ofHom (X := ZMod (p ^ n)) (Y := ZMod (p ^ m))
    { toFun := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
      map_add' := map_add _
      map_smul' := fun a x => by
        change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (PadicInt.toZModPow n a * x) =
          PadicInt.toZModPow m a * ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x
        rw [map_mul, ← PadicInt.zmod_cast_comp_toZModPow m n h]; rfl }
def galoisActionAwayP (g : Γ p) : Localization.Away (p : PadicComplexIntegers₃ p) →+* Localization.Away (p : PadicComplexIntegers₃ p) :=
  IsLocalization.Away.lift (p : PadicComplexIntegers₃ p) (g := (algebraMap _ _).comp (σO g))
    (by rw [RingHom.comp_apply, map_natCast]; exact IsLocalization.Away.algebraMap_isUnit _)
def pullbackExt {Y : Scheme.{0}} (γ : Y ⟶ Y) {M : ModuleCat.{0} ℤ_[p]} {i : ℕ}
    (x : Abelian.Ext (EtaleCohomologyTheory.one ℤ_[p] Y) ((EtaleCohomologyTheory.cst ℤ_[p] Y).obj M) i) :
    Abelian.Ext (EtaleCohomologyTheory.one ℤ_[p] Y) ((EtaleCohomologyTheory.cst ℤ_[p] Y).obj M) i :=
  (Abelian.Ext.mk₀ ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] γ).inv.app _)).comp
    ((x.mapExactFunctor (EtaleCohomologyTheory.pb ℤ_[p] γ)).comp (Abelian.Ext.mk₀ ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] γ).hom.app M)) (add_zero i))
    (zero_add i)
end St

def SheafFunctorStatements.Exact : Prop := ∀ {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
  {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)
  (Λ : Type) [CommRing Λ], PreservesFiniteLimits (Phi f J Λ) ∧
    PreservesFiniteColimits (Phi f J Λ)
def SheafFunctorStatements.Alpha : Prop := ∀ {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
  {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀),
  ∃ α : ∀ i n, Abelian.Ext (EtaleCohomologyTheory.one ℤ_[p] (GeometricFibre₂ f φ₀)) ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n)) i →ₗ[ℤ_[p]] ZModPowCohomology ι f i n,
    (∀ i n m (h : m ≤ n) x, ZModPowCohomology.r ι f i h (α i n x) =
      α i m (x.comp (Abelian.Ext.mk₀ ((EtaleCohomologyTheory.cst ℤ_[p] _).map (ZModPowModule.r h))) (add_zero i))) ∧
    (∀ (g : Fix ι) (σ : Ω →+* Ω), σ.comp φ₀ = φ₀ → J.j.comp σ = (galoisActionAwayP g.1).comp J.j →
      ∀ i n x, α i n (pullbackExt (UnitarySimilitudeShimura.galMap f φ₀ σ) x) = ZModPowCohomology.act ι f g i n (α i n x)) ∧
    (∀ i n x (k l : ℕ) (h : i + k = l) (z : Abelian.Ext ((EtaleCohomologyTheory.cst ℤ_[p] (GeometricFibre₂ f φ₀)).obj (ZModPowModule p n))
      ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n)) k), α i n x = 0 → α l n (x.comp z h) = 0)
end EtaleSheafToFunctor
end
end PerfectRingCohomology
