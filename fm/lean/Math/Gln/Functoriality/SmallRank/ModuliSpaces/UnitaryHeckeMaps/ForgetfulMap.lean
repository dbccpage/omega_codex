import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.MorphismExtGeometricPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.FactorOfGeometricPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.Hk.HeckeMapGenericPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {R : Type} [CommRing R]

theorem gen_of_flat [IsDedekindDomain R] {X : SmallScheme₄} (f : X ⟶ Sp R) [Flat f] (x : X) :
    ∃ y : X, y ⤳ x ∧ (f.base y).asIdeal = ⊥ :=
  ((clos_holds R (FractionRing R)).2 X (pullback f (spm (algebraMap R (FractionRing R)))) f (pullback.snd _ _)
    (pullback.fst _ _) (IsPullback.of_hasPullback _ _)).2.1 x

variable (R) in
abbrev GeometricGenericField₂ [IsDomain R] : Type := AlgebraicClosure (FractionRing R)
variable (R) in
def gp [IsDomain R] : R →+* GeometricGenericField₂ R := (algebraMap (FractionRing R) (GeometricGenericField₂ R)).comp (algebraMap R (FractionRing R))

theorem genericPointHom_injective [IsDomain R] : Function.Injective (gp R) :=
  (algebraMap (FractionRing R) (GeometricGenericField₂ R)).injective.comp (IsFractionRing.injective R _)

instance [IsDomain R] [CharZero R] : CharZero (GeometricGenericField₂ R) := charZero_of_injective_ringHom (genericPointHom_injective (R := R))

theorem locallyOfFinitePresentation_of_dedekind [IsDedekindDomain R] {X : SmallScheme₄} (f : X ⟶ Sp R) [LocallyOfFiniteType f] :
    LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance

theorem ext_gen [IsDedekindDomain R] {X Y : SmallScheme₄} (f : X ⟶ Sp R) [Flat f] [LocallyOfFiniteType f] [IsReduced X]
    (g : Y ⟶ Sp R) [IsSeparated g] {a b : X ⟶ Y} (ha : a ≫ g = f) (hb : b ≫ g = f)
    (h : ∀ x : Sp (GeometricGenericField₂ R) ⟶ X, x ≫ f = spm (gp R) → x ≫ a = x ≫ b) : a = b :=
  have := locallyOfFinitePresentation_of_dedekind f
  ext_of_forall_geometricPoint_comp_eq_of_flat (gp R) genericPointHom_injective f g ha hb h

theorem lift_gen [IsDedekindDomain R] {X Y Z : SmallScheme₄} (f : X ⟶ Sp R) [Flat f] [LocallyOfFiniteType f] [IsReduced X]
    (c : Z ⟶ Y) [IsClosedImmersion c] (φ : X ⟶ Y)
    (h : ∀ x : Sp (GeometricGenericField₂ R) ⟶ X, x ≫ f = spm (gp R) → ∃ z : Sp (GeometricGenericField₂ R) ⟶ Z, z ≫ c = x ≫ φ) :
    ∃ ψ : X ⟶ Z, ψ ≫ c = φ :=
  have := locallyOfFinitePresentation_of_dedekind f
  (IsClosedImmersion.existsUnique_comp_eq_of_forall_geometricPoint_exists_comp_eq_of_flat
    (gp R) genericPointHom_injective f c φ h).exists

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem isUnit_discriminant_of_level {l : Lev D} (ok : l.Ok s₀) {Ω : Type} [Field Ω] (s : R →+* Ω) : IsUnit ((s.comp s₀) D.dis) :=
  ok.2.2.map s

theorem locallyOfFiniteType_and_isSeparated₂ {l : Lev D} (S : Sh l s₀) : LocallyOfFiniteType S.f ∧ IsSeparated S.f := by
  obtain ⟨h1, h2⟩ := locallyOfFiniteType_and_isSeparated_of_qProj S.qp
  have := S.cl
  exact ⟨inferInstance, inferInstance⟩

theorem mono_c' {l : Lev D} (S : Sh l s₀) : Mono S.c := by
  have := S.cl; infer_instance

theorem pts' {l : Lev D} (S : Sh l s₀) (ok : l.Ok s₀) (lc : LevelStructureCalculus) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hs : Function.Injective s) (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm s) :
    ∃ (u : NaiveModuliObject₃ l Ω) (p : InfiniteLevelPoint₃ D (s.comp s₀)), S.pt s u = x ≫ S.c ∧ IsImageAtLevel₃ l p u := by
  obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have had : u.Adm (s.comp s₀) := (S.adm s u hs).1 ⟨x, hu.symm⟩
  obtain ⟨p, hp⟩ := ((lc k D Ω (s.comp s₀) l (isUnit_discriminant_of_level ok s)).1 u).1 had
  exact ⟨u, p, hu, hp⟩

theorem lift' {l : Lev D} (S : Sh l s₀) (ok : l.Ok s₀) (lc : LevelStructureCalculus) (en : Entry) {Ω : Type}
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hs : Function.Injective s) (p : InfiniteLevelPoint₃ D (s.comp s₀)) :
    ∃ (u : NaiveModuliObject₃ l Ω) (x : Sp Ω ⟶ S.X), IsImageAtLevel₃ l p u ∧ x ≫ S.c = S.pt s u := by
  obtain ⟨u, hu⟩ := en k D Ω (s.comp s₀) l p
  have had := ((lc k D Ω (s.comp s₀) l (isUnit_discriminant_of_level ok s)).1 u).2 ⟨p, hu⟩
  obtain ⟨x, hx⟩ := (S.adm s u hs).2 had
  exact ⟨u, x, hu, hx⟩

theorem spc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    spm (b.comp a) = spm b ≫ spm a := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem specMap_injective_ringHom₃ {A B : Type} [CommRing A] [CommRing B] {a b : A →+* B} (h : spm a = spm b) : a = b :=
  Hf.specMap_injective₇ h

theorem comp_structure_eq_specMap_of_pt {l : Lev D} (S : Sh l s₀) {T : Type} [CommRing T] {s : R →+* T} {u : NaiveModuliObject₃ l T} {x : Sp T ⟶ S.X}
    (h : S.pt s u = x ≫ S.c) : x ≫ S.f = spm s := by
  show x ≫ S.c ≫ S.π = _
  rw [← Category.assoc, ← h, S.pt_over]

theorem tors_pt (ob : ObjectBaseChangeCompatibility) (lc : LevelStructureCalculus) {S' : Sh (i.full M hM) s₀} (ok : i.Ok s₀) {T Ω : Type} [CommRing T]
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : R →+* T} {u : NaiveModuliObject₃ (i.full M hM) T} {x : Sp T ⟶ S'.X}
    (hu : S'.pt s u = x ≫ S'.c) (ψ : T →+* Ω) (hψ : Function.Injective (ψ.comp s)) :
    ∃ (u₁ u₂ : NaiveModuliObject₃ (i.full M hM) Ω) (g₁ : u₁.X.A ⟶ u.X.A) (p : InfiniteLevelPoint₃ D ((ψ.comp s).comp s₀)), u.IsNaiveObjectBaseChange₃ ψ u₁ g₁ ∧
      IsImageAtLevel₃ (i.full M hM) p u₂ ∧ u₁.Iso u₂ ∧ u₂.Iso u₁ ∧ S'.pt (ψ.comp s) u₂ = spm ψ ≫ x ≫ S'.c := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D T Ω ψ).1 _ u
  have e1 := S'.pt_bc s ψ u u₁ g₁ b₁
  have hx : (spm ψ ≫ x) ≫ S'.f = spm (ψ.comp s) := by
    rw [Category.assoc, comp_structure_eq_specMap_of_pt S' hu, spc]
  obtain ⟨u₂, p, hu₂, hp⟩ := pts' S' ok lc (ψ.comp s) hψ (spm ψ ≫ x) hx
  have e2 : S'.pt (ψ.comp s) u₂ = spm ψ ≫ x ≫ S'.c := by rw [hu₂, Category.assoc]
  have e3 : S'.pt (ψ.comp s) u₁ = spm ψ ≫ x ≫ S'.c := by rw [e1, hu]
  exact ⟨u₁, u₂, g₁, p, b₁, hp, (S'.pt_iff _ _ _).1 (e3.trans e2.symm), (S'.pt_iff _ _ _).1 (e2.trans e3.symm), e2⟩

theorem chart [IsDedekindDomain R] [CharZero R] (ob : ObjectBaseChangeCompatibility) (lc : LevelStructureCalculus) {S : Sh i s₀} {S' : Sh (i.full M hM) s₀}
    (ok : i.Ok s₀) {T : Type} [CommRing T] (w : Sp T ⟶ S'.X) (hw : IsOpenImmersion w) :
    ∃ aw : Sp T ⟶ S.X, aw ≫ S.f = w ≫ S'.f ∧ ∀ (E : Type) [CommRing E] (e : T →+* E) (sE : R →+* E)
      (u₁ : NaiveModuliObject₃ (i.full M hM) E) (h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0),
      S'.pt sE u₁ = spm e ≫ w ≫ S'.c → spm e ≫ aw ≫ S.c = S.pt sE (forget u₁ h₁) := by
  obtain ⟨l1, -⟩ := locallyOfFiniteType_and_isSeparated₂ S'
  have := S'.red
  have : Flat S'.f := S'.flat
  have : IsClosedImmersion S.c := S.cl
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S'.f)
  obtain ⟨u, hu⟩ := S'.pt_surj s (w ≫ S'.c) (by rw [Category.assoc]; exact hs.symm)
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have : Flat (spm s) := by rw [hs]; infer_instance
  have : LocallyOfFiniteType (spm s) := by rw [hs]; infer_instance
  have hgen : ∀ x : Sp (GeometricGenericField₂ R) ⟶ Sp T, x ≫ spm s = spm (gp R) →
      ∃ ψ : T →+* GeometricGenericField₂ R, spm ψ = x ∧ ψ.comp s = gp R := fun x hx => by
    obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq x
    exact ⟨ψ, rfl, specMap_injective_ringHom₃ (by rw [spc, hx])⟩
  have ht : ∀ r, i.m • u.Q (Fin.castAdd (2 * D.g) r) = 0 := fun r => by
    have := u.X.bundle.proper
    let q := Fin.castAdd (2 * D.g) r
    apply Subtype.ext
    refine ext_gen (spm s) (u.X.f ≫ spm s) ?_ ?_ fun x hx => ?_
    · rw [← Category.assoc, (i.m • u.Q q).2, Category.id_comp]
    · rw [← Category.assoc, (0 : u.X.Pt (𝟙 _)).2, Category.id_comp]
    · obtain ⟨ψ, rfl, hψ⟩ := hgen x hx
      obtain ⟨u₁, u₂, g₁, p, b₁, hp, i1, -, -⟩ := tors_pt ob lc ok hu ψ (by rw [hψ]; exact genericPointHom_injective)
      have hm : i.m • u₁.Q q = 0 := tors_iso i1 _ (torsion_of_levelImage hp r)
      have hh : spm ψ ≫ 𝟙 (Sp T) = spm ψ := Category.comp_id _
      have e2 : Obj.pu b₁.1 (𝟙 _) (spm ψ) (Category.id_comp _) (u₁.Q q) = Pt.res u.X (spm ψ) hh (u.Q q) :=
        Subtype.ext (by rw [Obj.pushforwardPoint_val, Pt.res_val]; exact b₁.2.2.2.2 q)
      have e3 : Pt.res u.X (spm ψ) hh (i.m • u.Q q) = Pt.res u.X (spm ψ) hh 0 := by
        rw [map_nsmul, ← e2, ← map_nsmul, hm, map_zero, map_zero]
      have := congrArg Subtype.val e3
      simpa only [Pt.res_val] using this
  let v := forget u ht
  obtain ⟨aw, haw⟩ := lift_gen (spm s) S.c (S.pt s v) fun x hx => by
    obtain ⟨ψ, rfl, hψ⟩ := hgen x hx
    have hi : Function.Injective (ψ.comp s) := by rw [hψ]; exact genericPointHom_injective
    obtain ⟨u₁, u₂, g₁, p, b₁, hp, i1, i2, -⟩ := tors_pt ob lc ok hu ψ hi
    have h₂ := torsion_of_levelImage hp
    have h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso i1 _ (h₂ r)
    have ad := ((lc k D _ ((ψ.comp s).comp s₀) i (isUnit_discriminant_of_level ok _)).1 (forget u₂ h₂)).2 ⟨p, levelImage_forget₂ h₂ hp⟩
    obtain ⟨z, hz⟩ := (S.adm (ψ.comp s) _ hi).2 ad
    refine ⟨z, hz.trans ?_⟩
    rw [← S.pt_bc s ψ v (forget u₁ h₁) g₁ (baseChange_forget₄ ht h₁ b₁)]
    exact (S.pt_iff _ _ _).2 (iso_forget h₂ h₁ i2)
  refine ⟨aw, ?_, fun E _ e sE u₁ h₁ he => ?_⟩
  · show aw ≫ S.c ≫ S.π = _
    rw [← Category.assoc, haw, S.pt_over, hs]
  · have hsE : sE = e.comp s := specMap_injective_ringHom₃ (by
      rw [spc, hs, ← comp_structure_eq_specMap_of_pt S' (x := spm e ≫ w) (he.trans (by rw [Category.assoc])), Category.assoc])
    subst hsE
    obtain ⟨u₂, g, b⟩ := (ob k D T E e).1 _ u
    have e1 := S'.pt_bc s e u u₂ g b
    have i1 : u₂.Iso u₁ := (S'.pt_iff _ _ _).1 (e1.trans (by rw [hu, he]))
    have h₂ : ∀ r, i.m • u₂.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso i1 _ (h₁ r)
    have e3 := S.pt_bc s e v (forget u₂ h₂) g (baseChange_forget₄ ht h₂ b)
    rw [haw, ← e3]
    exact (S.pt_iff _ _ _).2 (iso_forget h₂ h₁ i1)

end MiddleDegreeVanishing.SG.Hk.HeckeMapGenericPoints
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.Hk.HeckeMapGenericPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {R : Type} [CommRing R] {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D}
  {M : ℕ} {hM : 0 < M} {T C E : Type} [CommRing T] [CommRing C] [CommRing E]

theorem forget_ex [IsDedekindDomain R] [CharZero R] (ob : ObjectBaseChangeCompatibility) (lc : LevelStructureCalculus) (S : Sh i s₀)
    (S' : Sh (i.full M hM) s₀) (ok : i.Ok s₀) :
    ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ ∀ (Ω : Type) [Field Ω] (x : Sp Ω ⟶ S'.X) (s : R →+* Ω)
      (u : NaiveModuliObject₃ (i.full M hM) Ω) (h : ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0),
      S'.pt s u = x ≫ S'.c → x ≫ a ≫ S.c = S.pt s (forget u h) := by
  have hc : ∀ j, ∃ aw : S'.X.affineCover.X j ⟶ S.X, aw ≫ S.f = S'.X.affineCover.f j ≫ S'.f ∧
      ∀ (Ω : Type) [Field Ω] (z : Sp Ω ⟶ S'.X.affineCover.X j) (s : R →+* Ω) (u : NaiveModuliObject₃ (i.full M hM) Ω)
        (h : ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0), S'.pt s u = (z ≫ S'.X.affineCover.f j) ≫ S'.c →
        z ≫ aw ≫ S.c = S.pt s (forget u h) := fun j => by
    obtain ⟨aw, h1, h2⟩ := chart (S := S) ob lc ok (S'.X.affineCover.f j) (S'.X.affineCover.map_prop j)
    refine ⟨aw, h1, fun Ω _ z s u h hu => ?_⟩
    obtain ⟨e, rfl⟩ := Hf.exists_ringHom_spm_eq z
    exact h2 Ω e s u h (hu.trans (Category.assoc _ _ _))
  choose aw h1 P using hc
  obtain ⟨l1, -⟩ := locallyOfFiniteType_and_isSeparated₂ S'
  obtain ⟨-, l2⟩ := locallyOfFiniteType_and_isSeparated₂ S
  have := S'.red
  have : Flat S'.f := S'.flat
  have := mono_c' S
  have compat : ∀ x y, pullback.fst (S'.X.affineCover.f x) (S'.X.affineCover.f y) ≫ aw x =
      pullback.snd _ _ ≫ aw y := by
    intro x y
    have : IsReduced (pullback (S'.X.affineCover.f x) (S'.X.affineCover.f y)) :=
      isReduced_of_isOpenImmersion (pullback.fst _ _ ≫ S'.X.affineCover.f x)
    refine ext_gen (pullback.fst _ _ ≫ S'.X.affineCover.f x ≫ S'.f) S.f ?_ ?_ fun z hz => ?_
    · rw [Category.assoc, h1]
    · rw [Category.assoc, h1, ← Category.assoc, ← pullback.condition, Category.assoc]
    · obtain ⟨u, p, hu, hp⟩ := pts' S' ok lc (gp R) genericPointHom_injective (z ≫ pullback.fst _ _ ≫ S'.X.affineCover.f x)
        (by simpa only [Category.assoc] using hz)
      have h₀ := torsion_of_levelImage hp
      rw [← cancel_mono S.c, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      rw [← Category.assoc z, ← Category.assoc z (pullback.snd _ _)]
      rw [P x _ _ (gp R) u h₀ (by rw [hu]; simp only [Category.assoc]),
        P y _ _ (gp R) u h₀ (by rw [hu]; simp only [Category.assoc, pullback.condition])]
  refine ⟨S'.X.affineCover.glueMorphisms aw compat, ?_, fun Ω _ x s u h hu => ?_⟩
  · refine S'.X.affineCover.hom_ext _ _ fun j => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc, h1]
  · obtain ⟨j, y, hy⟩ := S'.X.affineCover.exists_eq (x.base (IsLocalRing.closedPoint Ω))
    have hr : Set.range x.base ⊆ Set.range (S'.X.affineCover.f j).base := by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum Ω) t (IsLocalRing.closedPoint Ω)]
      exact ⟨y, hy⟩
    let x' := IsOpenImmersion.lift (S'.X.affineCover.f j) x hr
    have hx' : x' ≫ S'.X.affineCover.f j = x := IsOpenImmersion.lift_fac _ _ _
    have := P j Ω x' s u h (by rw [hx']; exact hu)
    rw [← this, ← hx', Category.assoc, Scheme.Cover.ι_glueMorphisms_assoc]

theorem pt_forget_eq_specMap_comp (S : Sh i s₀) {s : R →+* T} {φ : T →+* C} {v : NaiveModuliObject₃ i T} {vC : NaiveModuliObject₃ i C}
    {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₃ φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) {ψ : C →+* E} {u₁ : NaiveModuliObject₃ (i.full M hM) E}
    {g₁ : u₁.X.A ⟶ (add M hM vC q hq).X.A} (b₁ : (add M hM vC q hq).IsNaiveObjectBaseChange₃ ψ u₁ g₁) (h) :
    S.pt (ψ.comp (φ.comp s)) (forget u₁ h) = spm ψ ≫ spm φ ≫ S.pt s v := by
  have b' := baseChange_forget₄ (torsion_nsmul_add_Q_castAdd_eq_zero hq) h b₁
  exact (S.pt_bc (φ.comp s) ψ (forget (add M hM vC q hq) (torsion_nsmul_add_Q_castAdd_eq_zero hq)) _ g₁ b').trans
    (congrArg (spm ψ ≫ ·) (((S.pt_iff _ _ _).2 (forget_add_iso hq _)).trans (S.pt_bc s φ v vC gC bC)))

theorem pt_of_nb' (ob : ObjectBaseChangeCompatibility) (S : Sh (i.full M hM) s₀) {s : R →+* C} {ζ : C →+* E}
    {uC : NaiveModuliObject₃ (i.full M hM) C} {u : NaiveModuliObject₃ (i.full M hM) E} {b : u.X.A ⟶ uC.X.A} (h : IsNaiveBaseChangeMorphism ζ uC u b) :
    S.pt (ζ.comp s) u = spm ζ ≫ S.pt s uC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ).1 _ uC
  obtain ⟨θ, -, hθ⟩ := naiveBaseChange_cancel₂ (ψ := RingHom.id _) h (nb_of_baseChange₂ b₁) (RingHom.id_comp _)
  rw [← S.pt_bc s ζ uC u₁ g₁ b₁]
  exact ((S.pt_iff _ u₁ u).2 (IsNaiveBaseChangeMorphism.iso_iff.2 ⟨θ, hθ⟩)).symm

theorem inj_pt' (ob : ObjectBaseChangeCompatibility) (S : Sh (i.full M hM) s₀) {φ : T →+* C} {v : NaiveModuliObject₃ i T} {vC : NaiveModuliObject₃ i C}
    {gC : vC.X.A ⟶ v.X.A} (hC : IsNaiveBaseChangeMorphism φ v vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) (s : R →+* C) (hn : IsUnit (i.n : E)) (ζ₁ ζ₂ : C →+* E)
    (e₁ : ζ₁.comp φ = ζ₂.comp φ) (es : ζ₂.comp s = ζ₁.comp s)
    (hp : spm ζ₁ ≫ S.pt s (add M hM vC q hq) = spm ζ₂ ≫ S.pt s (add M hM vC q hq)) (j) :
    spm ζ₁ ≫ (q j).1 ≫ gC = spm ζ₂ ≫ (q j).1 ≫ gC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ₁).1 _ (add M hM vC q hq)
  obtain ⟨u₂, g₂, b₂⟩ := (ob k D C E ζ₂).1 _ (add M hM vC q hq)
  have n₁ := nb_of_baseChange₂ b₁
  have n₂ := nb_of_baseChange₂ b₂
  have p₁ := S.pt_bc s ζ₁ _ u₁ g₁ b₁
  have p₂ := S.pt_bc s ζ₂ _ u₂ g₂ b₂
  rw [es] at p₂
  have iso : u₁.Iso u₂ := (S.pt_iff _ u₁ u₂).1 (p₁.trans (hp.trans p₂.symm))
  obtain ⟨θ, nθ⟩ := IsNaiveBaseChangeMorphism.iso_iff.1 iso
  have A₁ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₁.u (g₁ ≫ gC) := hC.b.comp n₁.b rfl
  have A₂ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₂.u (g₂ ≫ gC) := hC.b.comp n₂.b e₁.symm
  have A₃ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₁.u (θ ≫ g₂ ≫ gC) := A₂.comp nθ.b (RingHom.id_comp _)
  have heq := PolarisedLocalBaseChange.uniq i.hn hn A₁ A₃
  have c₁ := n₁.Q (Fin.natAdd i.r j)
  have c₂ := n₂.Q (Fin.natAdd i.r j)
  have c₃ := nθ.Q (Fin.natAdd i.r j)
  have c₁' : (u₁.Q (Fin.natAdd i.r j)).1 ≫ g₁ = spm ζ₁ ≫ (q j).1 :=
    c₁.trans (congrArg (spm ζ₁ ≫ ·) (add_new vC q hq j))
  have c₂' : (u₂.Q (Fin.natAdd i.r j)).1 ≫ g₂ = spm ζ₂ ≫ (q j).1 :=
    c₂.trans (congrArg (spm ζ₂ ≫ ·) (add_new vC q hq j))
  rw [specMap_ringHom_id₆, Category.id_comp] at c₃
  let x₁ : Sp E ⟶ u₁.X.A := (u₁.Q (Fin.natAdd i.r j)).1
  let x₂ : Sp E ⟶ u₂.X.A := (u₂.Q (Fin.natAdd i.r j)).1
  let g₁' : u₁.X.A ⟶ vC.X.A := g₁
  let g₂' : u₂.X.A ⟶ vC.X.A := g₂
  let qq : Sp E ⟶ vC.X.A := spm ζ₁ ≫ (q j).1
  calc spm ζ₁ ≫ (q j).1 ≫ gC = (x₁ ≫ g₁') ≫ gC := by
        rw [← Category.assoc]; exact congrArg (· ≫ gC) c₁'.symm
    _ = x₁ ≫ g₁' ≫ gC := Category.assoc _ _ _
    _ = x₁ ≫ θ ≫ g₂' ≫ gC := congrArg (x₁ ≫ ·) heq
    _ = (x₁ ≫ θ) ≫ g₂' ≫ gC := (Category.assoc _ _ _).symm
    _ = x₂ ≫ g₂' ≫ gC := congrArg (· ≫ g₂' ≫ gC) c₃
    _ = (x₂ ≫ g₂') ≫ gC := (Category.assoc _ _ _).symm
    _ = spm ζ₂ ≫ (q j).1 ≫ gC := by
        rw [← Category.assoc (spm ζ₂)]; exact congrArg (· ≫ gC) c₂'

theorem pt_mono' (ok : i.Ok s₀) (ob : ObjectBaseChangeCompatibility) (S : Sh (i.full M hM) s₀) {s : R →+* T} {φ : T →+* C} {v : NaiveModuliObject₃ i T}
    {vC : NaiveModuliObject₃ i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₃ φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0)
    (hun : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z')
    {W : SmallScheme₄} (z₁ z₂ : W ⟶ Sp C) (h₁ : z₁ ≫ spm φ = z₂ ≫ spm φ)
    (h₂ : z₁ ≫ S.pt (φ.comp s) (add M hM vC q hq) = z₂ ≫ S.pt (φ.comp s) (add M hM vC q hq)) : z₁ = z₂ := by
  refine GenericFibreUniqueness.ext_aff fun B _ r => ?_
  obtain ⟨ζ₁, hζ₁⟩ := Hf.exists_ringHom_spm_eq (r ≫ z₁)
  obtain ⟨ζ₂, hζ₂⟩ := Hf.exists_ringHom_spm_eq (r ≫ z₂)
  have e₁ : ζ₁.comp φ = ζ₂.comp φ := specMap_injective_ringHom₃ (by
    rw [spc, spc, hζ₁, hζ₂, Category.assoc, Category.assoc, h₁])
  have es : ζ₂.comp (φ.comp s) = ζ₁.comp (φ.comp s) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, e₁]
  have hn : IsUnit (i.n : B) := by
    simpa using ok.1.map (ζ₁.comp (φ.comp s))
  have := inj_pt' ob S (nb_of_baseChange₂ bC) q hq (φ.comp s) hn ζ₁ ζ₂ e₁ es (by
    rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₂])
  rw [← hζ₁, ← hζ₂]
  exact hun _ _ _ (by rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₁]) this


theorem dom_of_smooth [IsDedekindDomain R] (c : R →+* C) (h : Smooth (spm c)) (x : PrimeSpectrum C) :
    IsDomain (Localization.AtPrime x.asIdeal) := by
  have hc : c.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h
  algebraize [c]
  exact (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
    R C x.asIdeal _).1

theorem min_uniq (x : PrimeSpectrum C) [IsDomain (Localization.AtPrime x.asIdeal)] {q q' : Ideal C}
    (hq : q ∈ minimalPrimes C) (hq' : q' ∈ minimalPrimes C) (h : q ≤ x.asIdeal) (h' : q' ≤ x.asIdeal) : q = q' := by
  let I := RingHom.ker (algebraMap C (Localization.AtPrime x.asIdeal))
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have key : ∀ {b : Ideal C}, b ∈ minimalPrimes C → b ≤ x.asIdeal → b = I := fun {b} hb hx => by
    have hp : b.IsPrime := hb.1.1
    have hIb : I ≤ b := fun a ha => by
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff x.asIdeal.primeCompl _ a).1 ha
      exact (hp.mem_or_mem (hm ▸ b.zero_mem)).resolve_left fun h' => m.2 (hx h')
    exact le_antisymm (hb.2 ⟨hI, bot_le⟩ hIb) hIb
  rw [key hq h, key hq' h']

theorem clopen_part [IsNoetherianRing C] (hd : ∀ x : PrimeSpectrum C, IsDomain (Localization.AtPrime x.asIdeal))
    (B : Set (Ideal C)) : IsClopen {x : PrimeSpectrum C | ∃ q ∈ minimalPrimes C, q ∈ B ∧ q ≤ x.asIdeal} := by
  have cl : ∀ P : Set (Ideal C), P ⊆ minimalPrimes C → IsClosed {x : PrimeSpectrum C | ∃ q ∈ P, q ≤ x.asIdeal} := by
    intro P hP
    have : {x : PrimeSpectrum C | ∃ q ∈ P, q ≤ x.asIdeal} = ⋃ q ∈ P, PrimeSpectrum.zeroLocus (q : Set C) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]
    rw [this]
    exact ((minimalPrimes.finite_of_isNoetherianRing C).subset hP).isClosed_biUnion
      fun q _ => PrimeSpectrum.isClosed_zeroLocus _
  have h1 := cl (minimalPrimes C ∩ B) Set.inter_subset_left
  have h2 := cl (minimalPrimes C \ B) Set.diff_subset
  refine ⟨?_, ?_⟩
  · convert h1 using 3
    simp only [Set.mem_inter_iff, and_assoc]
  · rw [← isClosed_compl_iff]
    convert h2 using 1
    ext x
    have := hd x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_diff, not_exists, not_and]
    constructor
    · intro h
      obtain ⟨q, hq, hx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) (bot_le : (⊥ : Ideal C) ≤ _)
      exact ⟨q, ⟨hq, fun hb => h q hq hb hx⟩, hx⟩
    · rintro ⟨q, ⟨hq, hb⟩, hx⟩ q' hq' hb' hx'
      exact hb (min_uniq x hq hq' hx hx' ▸ hb')

end MiddleDegreeVanishing.SG.Hk.HeckeMapGenericPoints
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.Hk.HeckeMapGenericPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {R : Type} [CommRing R] {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D}
  {M : ℕ} {hM : 0 < M} {T : Type} [CommRing T]

def HasForgetPointDescription {S : Sh i s₀} {S' : Sh (i.full M hM) s₀} (a : S'.X ⟶ S.X) : Prop :=
  ∀ (Ω : Type) [Field Ω] (x : Sp Ω ⟶ S'.X) (s : R →+* Ω) (u : NaiveModuliObject₃ (i.full M hM) Ω)
    (h : ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0), S'.pt s u = x ≫ S'.c → x ≫ a ≫ S.c = S.pt s (forget u h)

theorem lift_set {l : Lev D} (S : Sh l s₀) {Z : SmallScheme₄} [IsReduced Z] (f : Z ⟶ S.M)
    (h : Set.range f.base ⊆ Set.range S.c.base) : ∃ g : Z ⟶ S.X, g ≫ S.c = f := by
  have := S.cl
  have : Surjective (pullback.snd S.c f) := ⟨fun z => by
    have hz : z ∈ Set.range (pullback.snd S.c f).base := by
      rw [Scheme.Pullback.range_snd]
      exact h ⟨z, rfl⟩
    exact hz⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd S.c f)
  exact ⟨inv (pullback.snd S.c f) ≫ pullback.fst S.c f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem specMap_asIdeal_eq_bot_of_injective {Ω : Type} [Field Ω] {σ : R →+* Ω} (hσ : Function.Injective σ) (t : Sp Ω) :
    ((spm σ).base t).asIdeal = ⊥ := by
  have e : ((spm σ).base t).asIdeal = (PrimeSpectrum.asIdeal t).comap σ := rfl
  have e2 : PrimeSpectrum.asIdeal t = ⊥ := Ideal.eq_bot_of_prime _
  rw [e, e2]
  exact Ideal.comap_bot_of_injective σ hσ

theorem isFinite_etale_pullback_forget [IsDedekindDomain R] [CharZero R] (ob : ObjectBaseChangeCompatibility) (lc : LevelStructureCalculus) (rc : RelCalc) {S : Sh i s₀}
    {S' : Sh (i.full M hM) s₀} (ok : i.Ok s₀) (hmu : IsUnit (i.m : R)) (hMu : IsUnit (M : R)) (hsm : Smooth S.f)
    {a : S'.X ⟶ S.X} (ha : a ≫ S.f = S'.f) (hD : HasForgetPointDescription a) (w : Sp T ⟶ S.X) (hw : IsOpenImmersion w) :
    IsFinite (pullback.snd a w) ∧ Etale (pullback.snd a w) := by
  obtain ⟨h1, h1'⟩ := locallyOfFiniteType_and_isSeparated₂ S'
  obtain ⟨h2, h3⟩ := locallyOfFiniteType_and_isSeparated₂ S
  have := S.red
  have := S'.red
  have := S.cl
  have := S'.cl
  have := mono_c' S
  have := mono_c' S'
  have : Flat S'.f := S'.flat
  have : Flat S.f := S.flat
  have : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S.f)
  obtain ⟨v, hv⟩ := S.pt_surj s (w ≫ S.c) (by rw [Category.assoc]; exact hs.symm)
  have hN : 0 < i.m * M := Nat.mul_pos i.hm hM
  have hNu : IsUnit ((i.m * M : ℕ) : T) := by
    have hK : IsUnit ((i.m * M : ℕ) : R) := by rw [Nat.cast_mul]; exact hmu.mul hMu
    simpa using hK.map s
  obtain ⟨C, _, φ, qt, hfin, het, htq, hex, hun⟩ := exists_affine_representing_tuples v.X hN hNu (2 * D.g)
  obtain ⟨vC, gC, bC⟩ := (ob k D T C φ).1 i v
  have nC := nb_of_baseChange₂ bC
  choose q hq0 using fun j => Obj.exists_pu_eq nC.b.bc (𝟙 _) (spm φ) (Category.id_comp _) (qt j)
  have hq : ∀ j, (i.m * M) • q j = 0 := fun j => Obj.pushforwardPoint_injective nC.b.bc _ _ (Category.id_comp _) (by
    rw [map_nsmul, hq0, htq, map_zero])
  have hqv : ∀ j, (q j).1 ≫ gC = (qt j).1 := fun j => congrArg Subtype.val (hq0 j)
  have EX : ∀ {E : Type} [CommRing E] (e : T →+* E) (y : Fin (2 * D.g) → v.X.Pt (spm e)),
      (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1 := fun {E} _ e y hy => by
    obtain ⟨z, hz1, hz2⟩ := hex (Sp E) (spm e) y hy
    obtain ⟨ζ, rfl⟩ := Hf.exists_ringHom_spm_eq z
    refine ⟨ζ, specMap_injective_ringHom₃ (by rw [spc, hz1]), fun j => ?_⟩
    rw [hqv, hz2]
  have UN : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z' := fun W z z' h h' =>
    hun W z z' h fun j => by simpa only [hqv] using h' j
  let uC := add M hM vC q hq
  let cC := S'.pt (φ.comp s) uC
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have : IsLocallyNoetherian (Sp T) := isLocallyNoetherian_of_isOpenImmersion w
  have : IsReduced (Sp C) := isReduced_of_etale (spm φ)
  have hfc : spm φ ≫ w ≫ S.f = spm (φ.comp s) := by rw [← hs, spc]
  have : Smooth (w ≫ S.f) := inferInstance
  have hsm' : Smooth (spm (φ.comp s)) := by rw [← hfc]; infer_instance
  have : Flat (spm (φ.comp s)) := by rw [← hfc]; infer_instance
  have : LocallyOfFiniteType (spm (φ.comp s)) := by rw [← hfc]; infer_instance
  have : IsLocallyNoetherian (Sp C) := LocallyOfFiniteType.isLocallyNoetherian (spm (φ.comp s))
  have : IsNoetherianRing C := isLocallyNoetherian_Spec.1 ‹IsLocallyNoetherian (Sp C)›
  obtain ⟨U, hU⟩ := S'.opn
  let fC := spm (φ.comp s)
  have hov : cC ≫ S'.π = fC := S'.pt_over _ _
  have hπ : ∀ y, S'.π.base (cC.base y) = fC.base y := fun y => by rw [← Scheme.Hom.comp_apply, hov]
  let P : Set (PrimeSpectrum C) := fun x => cC.base x ∈ Set.range S'.c.base
  have hPc : IsClosed P := S'.c.isClosedEmbedding.isClosed_range.preimage cC.continuous
  let Bi : Set (Ideal C) := fun y => ∃ h : y.IsPrime, cC.base (⟨y, h⟩ : PrimeSpectrum C) ∈ U
  let Zs : Set (PrimeSpectrum C) := {x | ∃ q ∈ minimalPrimes C, q ∈ Bi ∧ q ≤ x.asIdeal}
  have hZ : IsClopen Zs := clopen_part (dom_of_smooth (φ.comp s) hsm') Bi
  have hmin : ∀ (q : Ideal C) (hp : q.IsPrime), q ∈ minimalPrimes C →
      (fC.base (⟨q, hp⟩ : PrimeSpectrum C)).asIdeal = ⊥ := fun q hp hq => by
    obtain ⟨y, hy, hy0⟩ := gen_of_flat fC (⟨q, hp⟩ : PrimeSpectrum C)
    have hle : PrimeSpectrum.asIdeal y ≤ q := (PrimeSpectrum.le_iff_specializes _ _).2 hy
    have : y = (⟨q, hp⟩ : PrimeSpectrum C) :=
      PrimeSpectrum.ext (le_antisymm hle (hq.2 ⟨y.isPrime, bot_le⟩ hle))
    rw [← this]; exact hy0
  have F1 : ∀ z ∈ Zs, z ∈ P := by
    rintro z ⟨q, hq, ⟨hp, hU'⟩, hqz⟩
    have h0 : (⟨q, hp⟩ : PrimeSpectrum C) ∈ P :=
      (hU _ (by rw [hπ]; exact hmin q hp hq)).1 hU'
    exact ((PrimeSpectrum.le_iff_specializes (⟨q, hp⟩ : PrimeSpectrum C) z).1 hqz).mem_closed hPc h0
  have F2 : ∀ x : PrimeSpectrum C, (fC.base x).asIdeal = ⊥ → x ∈ P → x ∈ Zs := fun x hx hxP => by
    have hxU := (hU _ (by rw [hπ]; exact hx)).2 hxP
    obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) (bot_le : (⊥ : Ideal C) ≤ _)
    have hp : q.IsPrime := hq.1.1
    have hs' := (PrimeSpectrum.le_iff_specializes (⟨q, hp⟩ : PrimeSpectrum C) x).1 hqx
    exact ⟨q, hq, ⟨hp, hs'.mem_open (U.2.preimage cC.continuous) hxU⟩, hqx⟩
  let Z : (Sp C).Opens := ⟨Zs, hZ.isOpen⟩
  have hZc : IsClosed (Set.range Z.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact hZ.isClosed
  have : IsClosedImmersion Z.ι := IsClosedImmersion.of_isPreimmersion _ hZc
  have : IsReduced (Z : SmallScheme₄) := isReduced_of_isOpenImmersion Z.ι
  let p : (Z : SmallScheme₄) ⟶ Sp T := Z.ι ≫ spm φ
  obtain ⟨g, hg⟩ := lift_set S' (Z.ι ≫ cC) (by
    rintro _ ⟨z, rfl⟩
    exact F1 _ z.2)
  have hZf : p ≫ w ≫ S.f = Z.ι ≫ fC := by simp only [p, Category.assoc, hfc, fC]
  have hf : p ≫ w ≫ S.f = g ≫ S'.f := by
    show _ = g ≫ S'.c ≫ S'.π
    rw [hZf, ← Category.assoc g, hg, Category.assoc, hov]
  have : Flat (p ≫ w ≫ S.f) := by rw [hZf]; infer_instance
  have : LocallyOfFiniteType (p ≫ w ≫ S.f) := by rw [hZf]; infer_instance
  have hW : g ≫ a = p ≫ w := by
    refine ext_gen (p ≫ w ≫ S.f) S.f (by rw [Category.assoc, ha, hf]) (Category.assoc _ _ _) fun x hx => ?_
    obtain ⟨ψ, hψ⟩ := Hf.exists_ringHom_spm_eq (x ≫ Z.ι)
    have hσ : ψ.comp (φ.comp s) = gp R := specMap_injective_ringHom₃ (by
      rw [spc, hψ, Category.assoc, ← hx, hZf]; first | done | rfl)
    obtain ⟨u₁, g₁, b₁⟩ := (ob k D C _ ψ).1 _ uC
    have p₁ := S'.pt_bc (φ.comp s) ψ uC u₁ g₁ b₁
    have hxg : (x ≫ g) ≫ S'.c = spm ψ ≫ cC := by rw [Category.assoc, hg, ← Category.assoc, ← hψ]
    have e₁ := p₁.trans hxg.symm
    obtain ⟨u₂, pp, hu₂, hp⟩ := pts' S' ok lc (ψ.comp (φ.comp s)) (hσ ▸ genericPointHom_injective) (x ≫ g) (comp_structure_eq_specMap_of_pt S' e₁)
    have i1 : u₁.Iso u₂ := (S'.pt_iff _ _ _).1 (e₁.trans hu₂.symm)
    have h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso i1 _ (torsion_of_levelImage hp r)
    have E := (hD _ (x ≫ g) _ u₁ h₁ e₁).trans (pt_forget_eq_specMap_comp S bC q hq b₁ h₁)
    rw [← cancel_mono S.c]
    simp only [Category.assoc] at E ⊢
    rw [E, hv, ← Category.assoc, hψ]
    simp only [p, Category.assoc]
  let β : (Z : SmallScheme₄) ⟶ pullback a w := pullback.lift g p hW
  have hβ1 : β ≫ pullback.fst a w = g := pullback.lift_fst _ _ _
  have hβ2 : β ≫ pullback.snd a w = p := pullback.lift_snd _ _ _
  have : IsReduced (pullback a w) := isReduced_of_isOpenImmersion (pullback.fst a w)
  have : IsSeparated a := by
    have : IsSeparated (a ≫ S.f) := by rw [ha]; exact h1'
    exact IsSeparated.of_comp a S.f
  have hm : Mono β := ⟨fun b₁ b₂ h => by
    rw [← cancel_mono Z.ι]
    refine pt_mono' ok ob S' (s := s) bC q hq UN _ _ ?_ ?_
    · have := congrArg (· ≫ pullback.snd a w) h
      simpa only [Category.assoc, hβ2, p] using this
    · have := congrArg (· ≫ pullback.fst a w ≫ S'.c) h
      simpa only [Category.assoc, hβ1, reassoc_of% hβ1, hg] using this⟩
  have : IsFinite (β ≫ pullback.snd a w) := by rw [hβ2]; infer_instance
  have hfb : IsFinite β := IsFinite.of_comp β (pullback.snd a w)
  have : IsClosedImmersion β := (IsClosedImmersion.iff_isFinite_and_mono β).mpr ⟨hfb, hm⟩
  have : Flat (pullback.fst a w ≫ S'.f) := inferInstance
  have : LocallyOfFiniteType (pullback.fst a w ≫ S'.f) := inferInstance
  obtain ⟨ρ, hρ⟩ := lift_gen (pullback.fst a w ≫ S'.f) β (𝟙 _) fun y hy => by
    obtain ⟨e, he⟩ := Hf.exists_ringHom_spm_eq (y ≫ pullback.snd a w)
    have hes : e.comp s = gp R := specMap_injective_ringHom₃ (by
      rw [spc, he, hs, Category.assoc, ← pullback.condition_assoc, ha, ← hy])
    have hxf : (y ≫ pullback.fst a w) ≫ S'.f = spm (gp R) := by rw [Category.assoc]; exact hy
    obtain ⟨u, pp, hu, hp⟩ := pts' S' ok lc (gp R) genericPointHom_injective _ hxf
    have h := torsion_of_levelImage hp
    have E1 := hD _ _ _ u h hu
    obtain ⟨vΩ, gΩ, bΩ⟩ := (ob k D T _ e).1 i v
    have E2 := S.pt_bc s e v vΩ gΩ bΩ
    rw [hes] at E2
    have iso : (forget u h).Iso vΩ := (S.pt_iff _ _ _).1 (by
      rw [← E1, E2, hv, ← Category.assoc (spm e), he]
      simp only [Category.assoc, pullback.condition_assoc])
    obtain ⟨θ, nθ⟩ := IsNaiveBaseChangeMorphism.iso_iff.1 iso
    have hκ := (nb_of_baseChange₂ bΩ).comp nθ (RingHom.id_comp _)
    obtain ⟨ζ, h1, b, hb⟩ := exists_lift_torsionScheme (nb_of_baseChange₂ bC) q hq (EX e) u h hκ
    have e3 := pt_of_nb' ob S' (s := φ.comp s) hb
    have hζs : ζ.comp (φ.comp s) = gp R := by rw [← RingHom.comp_assoc, h1, hes]
    rw [hζs, hu] at e3
    have hz : Set.range (spm ζ).base ⊆ Set.range Z.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      refine F2 _ ?_ ?_
      · have : (spm ζ ≫ fC) = spm (gp R) := by rw [← spc, hζs]
        rw [← Scheme.Hom.comp_apply, this]
        exact specMap_asIdeal_eq_bot_of_injective genericPointHom_injective t
      · refine ⟨(y ≫ pullback.fst a w).base t, ?_⟩
        rw [← Scheme.Hom.comp_apply, e3, Scheme.Hom.comp_apply]
    let z' := IsOpenImmersion.lift Z.ι (spm ζ) hz
    have hz' : z' ≫ Z.ι = spm ζ := IsOpenImmersion.lift_fac _ _ _
    refine ⟨z', ?_⟩
    rw [Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, hβ1, ← cancel_mono S'.c, Category.assoc, Category.assoc, hg, ← Category.assoc, hz',
        ← e3, Category.assoc]
    · rw [Category.assoc, hβ2]
      show z' ≫ Z.ι ≫ spm φ = _
      rw [← Category.assoc, hz', ← he, ← h1, spc]
  have : IsSplitEpi β := IsSplitEpi.mk' ⟨ρ, hρ⟩
  have : IsIso β := isIso_of_mono_of_isSplitEpi β
  have e : pullback.snd a w = inv β ≫ p := by rw [IsIso.eq_inv_comp, hβ2]
  rw [e]
  exact ⟨inferInstance, inferInstance⟩

end MiddleDegreeVanishing.SG.Hk.HeckeMapGenericPoints
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.Hk.HeckeMapGenericPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {R : Type} [CommRing R] {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* R} {i : Lev D}
  {M : ℕ} {hM : 0 < M}

theorem surj_gen [IsDedekindDomain R] [CharZero R] (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) {S : Sh i s₀}
    {S' : Sh (i.full M hM) s₀} (ok : i.Ok s₀) {a : S'.X ⟶ S.X} (hD : HasForgetPointDescription a) (y : S.X)
    (hy : (S.f.base y).asIdeal = ⊥) : y ∈ Set.range a.base := by
  have := mono_c' S
  let κ := S.X.residueField y
  let Ω := AlgebraicClosure κ
  obtain ⟨σ, hσ⟩ := Hf.exists_ringHom_spm_eq (spm (algebraMap κ Ω) ≫ S.X.fromSpecResidueField y ≫ S.f)
  have hpt : (spm (algebraMap κ Ω) ≫ S.X.fromSpecResidueField y).base (IsLocalRing.closedPoint Ω) = y := by
    rw [Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  have hinj : Function.Injective σ := by
    have e : (σ.comp (RingHom.id R)) = σ := rfl
    have h0 : ((spm σ).base (IsLocalRing.closedPoint Ω)).asIdeal = ⊥ := by
      rw [hσ, ← Category.assoc, Scheme.Hom.comp_apply, hpt]; exact hy
    have h1 : ((spm σ).base (IsLocalRing.closedPoint Ω)).asIdeal = (⊥ : Ideal Ω).comap σ := by
      have e2 : IsLocalRing.maximalIdeal Ω = ⊥ := IsLocalRing.maximalIdeal_eq_bot
      show (IsLocalRing.maximalIdeal Ω).comap σ = _
      rw [e2]
    rw [h1] at h0
    exact (RingHom.injective_iff_ker_eq_bot σ).2 h0
  have : CharZero Ω := charZero_of_injective_ringHom hinj
  let z : Sp Ω ⟶ S.X := spm (algebraMap κ Ω) ≫ S.X.fromSpecResidueField y
  have hz : z ≫ S.f = spm σ := by rw [hσ, Category.assoc]
  obtain ⟨v, p, hv, hp⟩ := pts' S ok lc σ hinj z hz
  obtain ⟨u, x, hu, hx⟩ := lift' S' ok lc en σ hinj p
  have h := torsion_of_levelImage hu
  have E := hD Ω x σ u h hx.symm
  have iso : (forget u h).Iso v := ((lc k D Ω (σ.comp s₀) i (isUnit_discriminant_of_level ok σ)).2.2 p p _ v (levelImage_forget₂ h hu) hp).2
    ⟨1, i.K.one_mem, (rc k D Ω _).1 p⟩
  have e3 : x ≫ a = z := by
    rw [← cancel_mono S.c, Category.assoc]
    exact E.trans (((S.pt_iff _ _ _).2 iso).trans hv)
  refine ⟨x.base (IsLocalRing.closedPoint Ω), ?_⟩
  rw [← Scheme.Hom.comp_apply, e3]
  exact hpt
end MiddleDegreeVanishing.SG.Hk.HeckeMapGenericPoints

namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels Hk.HeckeMapGenericPoints

theorem forgetfulMap_etale_holds : EtForR := by
  intro k _ _ D i M hM R _ _ _ s₀ S S' hs₀ ok hmu hMu hsm
  have ob := Done.object_baseChange_holds₂
  have lc := Done.levelStructureCalculus_holds₃
  have rc := Done.relCalc
  have en := Done.entry
  obtain ⟨a, ha, hD⟩ := forget_ex ob lc S S' ok
  have hfe : ∀ {T : Type} [CommRing T] (w : Sp T ⟶ S.X) (hw : IsOpenImmersion w),
      IsFinite (pullback.snd a w) ∧ Etale (pullback.snd a w) := fun {T} _ w hw =>
    isFinite_etale_pullback_forget ob lc rc ok hmu hMu hsm ha hD w hw
  have hfin : IsFinite a := IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) S.X.affineCover fun j =>
    (hfe (S.X.affineCover.f j) (S.X.affineCover.map_prop j)).1
  have het : Etale a := IsZariskiLocalAtTarget.of_openCover (P := @Etale) S.X.affineCover fun j =>
    (hfe (S.X.affineCover.f j) (S.X.affineCover.map_prop j)).2
  have : Flat S.f := S.flat
  refine ⟨a, hfin, het, ⟨fun y => ?_⟩, ha, fun Ω _ _ _ s p p' u u' x _ e0 e1 e2 e3 => ?_⟩
  · obtain ⟨y', hy', h0⟩ := gen_of_flat S.f y
    exact hy'.mem_closed a.isClosedMap.isClosed_range (surj_gen lc en rc ok hD y' h0)
  · have h := Hk.torsion_of_levelImage e1
    rw [hD Ω x s u h e3.symm]
    exact (S.pt_iff _ _ _).2 (((lc k D Ω (s.comp s₀) i (isUnit_discriminant_of_level ok s)).2.2 p p' _ u' (Hk.levelImage_forget₂ h e1) e2).2
      ⟨1, i.K.one_mem, e0⟩)
end MiddleDegreeVanishing.SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace DerivedPatching.HeckeImageGenericPoint
open MiddleDegreeVanishing.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem hit (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) {i i' : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (hs₀ : Function.Injective s₀) {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G} {a : S'.X ⟶ S.X}
    (ha : HeckePointDescription S S' δ a) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω)
    (hs : Function.Injective s) (y : Sp Ω ⟶ S.X) (hy : y ≫ S.f = spm s) : ∃ x : Sp Ω ⟶ S'.X, x ≫ a = y := by
  have hd : IsUnit ((s.comp s₀) D.dis) := isUnit_iff_ne_zero.mpr fun h =>
    Hk.discriminant_ne_zero₅ D (hs.comp hs₀ (by simpa using h))
  obtain ⟨u, hu⟩ := S.pt_surj s (y ≫ S.c) (by rw [Category.assoc]; exact hy)
  obtain ⟨p, hp⟩ := ((lc k D Ω _ i hd).1 u).1 ((S.adm s u hs).1 ⟨y, hu.symm⟩)
  obtain ⟨q, hq⟩ := ac k D Ω _ p δ⁻¹ hd
  have hr : Rel δ q p := by simpa using (rc k D Ω (s.comp s₀)).2.2.1 _ _ _ hq
  obtain ⟨v, hv⟩ := en k D Ω _ i' q
  obtain ⟨x, hx⟩ := (S'.adm s v hs).2 (((lc k D Ω _ i' hd).1 v).2 ⟨q, hv⟩)
  have : Mono S.c := by have := S.cl; infer_instance
  refine ⟨x, ?_⟩
  rw [← cancel_mono S.c, Category.assoc, ha.2 Ω s q p v u x hs hr hv hp hx, hu]

theorem mem_range_heckeMap_of_generic (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) {i i' : Lev D} {R : Type} [CommRing R]
    [CharZero R] {s₀ : 𝓞 k →+* R} (hs₀ : Function.Injective s₀) {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G}
    {a : S'.X ⟶ S.X} (ha : HeckePointDescription S S' δ a) (x : S.X) (hx : (S.f x).asIdeal = ⊥) : x ∈ Set.range a := by
  let Ω := AlgebraicClosure (S.X.residueField x)
  let y : Sp Ω ⟶ S.X := Spec.map (CommRingCat.ofHom (algebraMap (S.X.residueField x) Ω)) ≫
    S.X.fromSpecResidueField x
  let s : R →+* Ω := (Spec.preimage (y ≫ S.f)).hom
  have hy : y ≫ S.f = spm s := (Spec.map_preimage _).symm
  let o : Sp Ω := ⟨⊥, Ideal.isPrime_bot⟩
  have hyo : y o = x := by
    simp only [y, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x _
  have hs : Function.Injective s := by
    have h1 : (spm s o).asIdeal = ⊥ := by rw [← hy, Scheme.Hom.comp_apply, hyo]; exact hx
    refine (injective_iff_map_eq_zero s).2 fun r hr => ?_
    have h2 : r ∈ (spm s o).asIdeal := by show s r ∈ (⊥ : Ideal Ω); simpa using hr
    simpa [h1] using h2
  have : CharZero Ω := charZero_of_injective_ringHom hs
  obtain ⟨z, hz⟩ := hit lc en ac rc hs₀ ha Ω s hs y hy
  exact ⟨z o, by rw [← Scheme.Hom.comp_apply, hz, hyo]⟩

end DerivedPatching.HeckeImageGenericPoint
namespace MiddleDegreeVanishing.SG

theorem heckeMapSurjective_of (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) : HeckeMapSurjective := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' a hs₀ _ _ _ _ _ _ _ ha
  refine ⟨fun x => ?_⟩
  have : Flat S.f := S.flat
  let g : Sp R := ⟨⊥, Ideal.isPrime_bot⟩
  have hg : g ⤳ S.f x := (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  obtain ⟨x', hx', he⟩ := Flat.generalizingMap S.f hg
  have h := DerivedPatching.HeckeImageGenericPoint.mem_range_heckeMap_of_generic lc en ac rc hs₀ ha x' (by rw [he])
  exact hx'.mem_closed a.isClosedMap.isClosed_range h

theorem heckeMapSurjective_holds₂ : HeckeMapSurjective := heckeMapSurjective_of Done.levelStructureCalculus_holds₃ Done.entry Done.act Done.relCalc

end MiddleDegreeVanishing.SG
end
end
