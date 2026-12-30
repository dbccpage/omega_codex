import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.ComplexOperations
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.DegreeZero
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Existence
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.Pat.Ops
open Ch FreeDiagramCells
open ArtinAllFields.GammaSpaceModel Limits Pretriangulated
variable {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J] {X Y Z : Cx p J}

def DegreeZeroChainMap₂.hom (f : DegreeZeroChainMap₂ X Y) : X ⟶ Y := complexHomMk f.isMap

theorem hom_surj : Surjective (DegreeZeroChainMap₂.hom (X := X) (Y := Y)) := fun f => (exists_degreeZeroChainMap f.2).imp fun _ h => ComplexHom.ext h.symm

theorem DegreeZeroChainMap₂.hom_comp (f : DegreeZeroChainMap₂ X Y) (g : DegreeZeroChainMap₂ Y Z) : (f.comp g).hom = f.hom ≫ g.hom := rfl

theorem shortExact_of {R : Type} [CommRing R] (S : ShortComplex (J ⥤ ModuleCat.{0} R)) (inj : ∀ j, Injective (S.f.app j))
    (ex : ∀ j y, S.g.app j y = 0 → ∃ x, S.f.app j x = y) (su : ∀ j, Surjective (S.g.app j)) : S.ShortExact := by
  have a j := (ModuleCat.mono_iff_injective _).2 (inj j)
  have b j := (ModuleCat.epi_iff_surjective _).2 (su j)
  refine .mk' (S.exact_iff_isZero_homology.2 (Functor.isZero _ fun j => ?_)) (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
  exact .of_iso ((S.map ((evaluation _ _).obj j)).exact_iff_isZero_homology.1 ((ShortComplex.moduleCat_exact_iff _).2 (ex j)))
    (S.mapHomologyIso ((evaluation _ _).obj j)).symm

theorem IsShortExactComplexes₂.triangle {f : DegreeZeroChainMap₂ X Y} {g : DegreeZeroChainMap₂ Y Z} (s : IsShortExactComplexes₂ f g) :
    ∃ δ, Triangle.mk ((cxD p J).map f.hom) ((cxD p J).map g.hom) δ ∈ distTriang _ := by
  have key {X Y : Cx p J} (f : DegreeZeroChainMap₂ X Y) {j n} (y : (Y.isDG j).piece n) (h : ∃ x, f.f j x = y) : ∃ x : (X.isDG j).piece n, f.f j x = y :=
    let ⟨x, h⟩ := h; ⟨⟨_, (X.isDG j).part_mem n x⟩, by rw [f.part, h]; exact IsDifferentialGraded.part_self _ y.2⟩
  let S := ShortComplex.mk ((cochain p J).map f.hom) ((cochain p J).map g.hom)
    (HomologicalComplex.hom_ext _ _ fun n => SphericalLifts.nat_ext fun j x => Subtype.ext ((s.exact j _).2 ⟨x.1, rfl⟩))
  have : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => shortExact_of _
    (fun j x y h => Subtype.ext (s.inj j (congrArg Subtype.val h)))
    (fun j y h => (key f y ((s.exact j _).1 (congrArg Subtype.val h))).imp fun _ h => Subtype.ext h)
    fun j y => (key g y (s.surj j _)).imp fun _ h => Subtype.ext h
  exact ⟨_, DerivedCategory.triangleOfSES_distinguished this⟩

theorem pi_bijective {ι : Type} {V : ι → Cx p J} {P : Cx p J} {π : ∀ i, DegreeZeroChainMap₂ P (V i)} (h : IsPi V P fun i j => (π i).f j)
    {M : D (ZMod p) J} (e : (cxD p J).obj X ≅ M) : Bijective fun (φ : M ⟶ _) i => φ ≫ (cxD p J).map (π i).hom := by
  obtain ⟨T, _, fr, q⟩ := exists_free X
  replace e := q.iso ≪≫ e
  refine ⟨fun φ ψ k => (cancel_epi e.hom).1 ?_, fun φ => ?_⟩
  · obtain ⟨f, hf⟩ := complexToDerived_map_surjective fr (e.hom ≫ φ)
    obtain ⟨g, hg⟩ := complexToDerived_map_surjective fr (e.hom ≫ ψ)
    rw [← hf, ← hg]
    refine complexToDerived_map_eq_of_null (pi_null h fun i => (null_of_complexToDerived_map_eq fr (f := f ≫ (π i).hom) (g := g ≫ (π i).hom) ?_).congr
      fun j x => (((π i).f j).map_sub _ _).symm)
    simpa [hf, hg] using congrFun k i
  · choose f hf using fun i => hom_surj.exists.1 (complexToDerived_map_surjective fr (e.hom ≫ φ i))
    obtain ⟨g, hg⟩ := pi_lift h f
    refine ⟨e.inv ≫ (cxD p J).map g.hom, funext fun i => ?_⟩
    simp [← Functor.map_comp, show g.hom ≫ (π i).hom = (f i).hom from complexHomMk_ext (hg i), hf]

variable [StableData p]

section
variable {B C C' E : Type*} [Category* B] [Category* C] [Category* C'] [Category* E] (F : C ⥤ E) (G : Cx p J ⥤ E)

structure Model where
  Rep : ∀ {X A}, Lift X → (F.obj A ≅ G.obj X) → Prop
  obj : ∀ {X} (a : Lift X), ∃ A e, Rep (A := A) a e
  lift : ∀ {X A} (e : F.obj A ≅ G.obj X), ∃ a, Rep a e
  sp : ∀ {X Y A B a b} {e : F.obj A ≅ G.obj X} {e' : F.obj B ≅ G.obj Y} {f : DegreeZeroChainMap₂ X Y}, Rep a e → Rep b e' →
    (f.Sp a b ↔ ∃ φ, F.map φ ≫ e'.hom = e.hom ≫ G.map f.hom)

variable {F G}

def Model.of {L : B ⥤ C'} {F' : C' ⥤ E} {c : B ⥤ E} (fac : L ⋙ F' ≅ c) (mk : ∀ X A, (G.obj X ≅ c.obj A) → Lift X)
    (su : ∀ X a, ∃ A ε, mk X A ε = a)
    (sp : ∀ X Y A B ε η (f : DegreeZeroChainMap₂ X Y), f.Sp (mk X A ε) (mk Y B η) ↔ ∃ φ, conjMap fac φ = ε.inv ≫ G.map f.hom ≫ η.hom)
    (ι : C' ⥤ C) [ι.Full] (α : ι ⋙ F ≅ F') (ess : ∀ X A, (F.obj A ≅ G.obj X) → ∃ b, Nonempty (ι.obj (L.obj b) ≅ A)) : Model F G := by
  have : ∃ β : ∀ b, F.obj (ι.obj (L.obj b)) ≅ c.obj b, ∀ b b' φ, conjMap fac φ = (β b).inv ≫ F.map (ι.map φ) ≫ (β b').hom :=
    ⟨fun b => α.app _ ≪≫ fac.app b, fun b b' φ => by simp [conjMap, ← NatIso.naturality_1 α φ]⟩
  choose β hβ using this
  refine ⟨fun {X A} a e => ∃ b ε i, a = mk X b ε ∧ e = F.mapIso i ≪≫ β b ≪≫ ε.symm, fun a => ?_, fun e => ?_, ?_⟩
  · obtain ⟨b, ε, rfl⟩ := su _ a
    exact ⟨_, _, b, ε, .refl _, rfl, rfl⟩
  · obtain ⟨b, ⟨i⟩⟩ := ess _ _ e
    exact ⟨_, b, e.symm ≪≫ F.mapIso i.symm ≪≫ β b, i.symm, rfl, by ext; simp⟩
  · rintro X Y A B _ _ _ _ f ⟨b, ε, i, rfl, rfl⟩ ⟨b', η, k, rfl, rfl⟩
    rw [sp, (i.symm.homCongr k.symm).surjective.exists, ι.map_surjective.exists]
    refine exists_congr fun φ => ?_
    rw [← cancel_epi (F.mapIso i ≪≫ β b).hom, ← cancel_mono η.inv]
    simp [hβ]

theorem Model.pi (M : Model F G) {ι : Type} [HasProductsOfShape ι C] [PreservesLimitsOfShape (Discrete ι) F] {V : ι → Cx p J} {P}
    {π : ∀ i, DegreeZeroChainMap₂ P (V i)} (a : ∀ i, Lift (V i)) (inj : Injective fun (φ : G.obj P ⟶ _) i => φ ≫ G.map (π i).hom)
    (h : ∀ A, Bijective fun (φ : F.obj A ⟶ _) i => φ ≫ G.map (π i).hom) :
    ∃ b, (∀ i, (π i).Sp b (a i)) ∧ ∀ (T : Cx p J) (t) (f : DegreeZeroChainMap₂ T P), (∀ i, (f.comp (π i)).Sp t (a i)) → f.Sp t b := by
  choose A e r using fun i => M.obj (a i)
  have lim := isLimitOfHasProductOfPreservesLimit F A
  obtain ⟨u, hu⟩ := (h (∏ᶜ A)).2 fun i => F.map (Pi.π A i) ≫ (e i).hom
  simp only [funext_iff] at hu
  obtain ⟨v, hv⟩ : ∃ v : G.obj P ⟶ F.obj (∏ᶜ A), ∀ i, v ≫ F.map (Pi.π A i) = G.map (π i).hom ≫ (e i).inv :=
    ⟨_, fun i => lim.fac (Fan.mk _ fun i => G.map (π i).hom ≫ (e i).inv) ⟨i⟩⟩
  obtain ⟨b, hb⟩ := M.lift ⟨u, v, lim.hom_ext fun i => by simp [hv, reassoc_of% hu], inj (by simp [hu, reassoc_of% hv])⟩
  refine ⟨b, fun i => (M.sp hb (r i)).2 ⟨_, (hu i).symm⟩, fun T t f s => ?_⟩
  obtain ⟨B, e', r'⟩ := M.obj t
  choose φ hφ using fun i => (M.sp r' (r i)).1 (s i)
  exact (M.sp r' hb).2 ⟨Pi.lift φ, (h B).1 (by simp [hu, ← F.map_comp_assoc, hφ, DegreeZeroChainMap₂.hom_comp])⟩

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive E] [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [F.CommShift ℤ]
  [F.IsTriangulated]

theorem Model.exists_spherical_iff_of_distTriang (M : Model F G) {f : DegreeZeroChainMap₂ X Y} {g : DegreeZeroChainMap₂ Y Z} (h : ∃ δ, Triangle.mk (G.map f.hom) (G.map g.hom) δ ∈ distTriang E) (b) :
    (∃ a, f.Sp a b) ↔ ∃ c, g.Sp b c := by
  obtain ⟨δ, h⟩ := h
  obtain ⟨B, e', r'⟩ := M.obj b
  constructor <;> rintro ⟨a, s⟩ <;> obtain ⟨A, e, r⟩ := M.obj a
  · obtain ⟨φ, hφ⟩ := (M.sp r r').1 s
    obtain ⟨W, ψ, _, t⟩ := distinguished_cocone_triangle φ
    replace t := F.map_distinguished _ t
    obtain ⟨u, h₁, h₂⟩ := complete_distinguished_triangle_morphism _ _ t h e.hom e'.hom hφ
    have := isIso₃_of_isIso₁₂ (by exact ⟨e.hom, e'.hom, u, hφ, h₁, h₂⟩) t h (by exact e.isIso_hom) (by exact e'.isIso_hom)
    have : IsIso u := this
    obtain ⟨c, r⟩ := M.lift (A := W) (X := Z) (@asIso _ _ _ _ u this)
    exact ⟨c, (M.sp r' r).2 ⟨ψ, h₁⟩⟩
  · obtain ⟨φ, hφ⟩ := (M.sp r' r).1 s
    obtain ⟨W, ψ, _, t⟩ := distinguished_cocone_triangle₁ φ
    replace t := F.map_distinguished _ t
    obtain ⟨u, h₁, h₂⟩ := complete_distinguished_triangle_morphism₁ _ _ t h e'.hom e.hom hφ
    have : IsIso u := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ u e'.hom e.hom h₁ hφ h₂) t h e'.isIso_hom e.isIso_hom
    obtain ⟨c, r⟩ := M.lift (A := W) (X := X) (@asIso _ _ _ _ u this)
    exact ⟨c, (M.sp r r').2 ⟨ψ, h₁⟩⟩
end

theorem basic [Stable p] (mk : ∀ {X : Cx p J}, GammaLift X → Lift X) (su : ∀ X, Surjective (mk (X := X)))
    (sp : ∀ {X Y : Cx p J} (a b) (f : X ⟶ Y), Sph (𝟭 J) (mk a) (mk b) 0 f.fn ↔ SphericalLifts.ComesFromRoof a b f) : Basic p J := by
  have h₁ X : ∀ a : Lift X, ∃ A ε, mk (.ofIso A ε) = a := (su X).forall.2 fun a =>
    ⟨a.sp, a.iso, ((sp _ _ (𝟙 X)).2 ((SphericalLifts.roof_ofIso_left_iff _ _ _).2 (by simpa using SphericalLifts.spherical_id a.sp))).eq⟩
  have h₂ X Y A B ε η (f : DegreeZeroChainMap₂ X Y) := ((sp _ _ f.hom).trans (SphericalLifts.roof_ofIso_ofIso_iff A B ε η _)).trans (spherical_iff _)
  obtain ⟨S⟩ := nonempty_stab p J
  have ess := (Localization.essSurj (toHo p J) (stableHomologyEquivalences p J)).mem_essImage
  have M : Model (homotopyChains p J) (cxD p J) := .of (homotopyChainsFac p J) _ h₁ h₂ (𝟭 _) (Functor.leftUnitor _) fun _ A _ => ess A
  have N : Model S.ch (cxD p J) := .of (homotopyChainsFac p J) _ h₁ h₂ S.ι S.chIso fun X A e => (S.connective A).1 <| by
    have : ((cochain p J).obj X).IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun n l =>
      (SphericalLifts.isZero_cochain X n).resolve_left fun ⟨k, (h : -(k : ℤ) = n)⟩ => by omega
    have : ((cxD p J).obj X).IsLE 0 := inferInstanceAs ((DerivedCategory.Q.obj ((cochain p J).obj X)).IsLE 0)
    exact DerivedCategory.TStructure.t.isLE_of_iso e.symm 0
  refine ⟨fun a h => M.pi a (pi_bijective h (.refl _)).1 fun A => ?_, fun s h => (N.exists_spherical_iff_of_distTriang s.triangle _).1 ⟨_, h⟩,
    fun s h => (N.exists_spherical_iff_of_distTriang s.triangle _).2 ⟨_, h⟩⟩
  obtain ⟨A, ⟨i⟩⟩ := ess A
  exact pi_bijective h (chainComplexDerivedIso p A ≪≫ ((homotopyChainsFac p J).app A).symm ≪≫ (homotopyChains p J).mapIso i)

end ArtinAllFields.SphereSpectrum.Pat.Ops
