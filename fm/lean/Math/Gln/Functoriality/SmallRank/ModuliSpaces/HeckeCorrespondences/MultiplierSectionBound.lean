import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ModuliSchemeExistence
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.HomFunctorRepresentable
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped MonoidalCategory
noncomputable section
namespace MiddleDegreeVanishing.GlobalSectionsBound
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl MiddleDegreeVanishing.SG MiddleDegreeVanishing.SG.Md MiddleDegreeVanishing.AbelianHomFunctor
open _root_.UnitaryShimuraModels.Md (Sys rm specMap_ringHomOfSpec eq_of_specMap_eq₄ chi chi_le eulerChar_tensorPower eulerChar_eq_geomFibreH0Finrank smoothOfRelativeDimension_structureMap)
theorem hh2_le {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ} {X Y : AbS κ g} {L : X.A.Modules} {M : Y.A.Modules}
    (hL : Inv L) (hM : Inv M) (hv : Scheme.Modules.ClosedImmersionBySections L X.f)
    (hv' : Scheme.Modules.ClosedImmersionBySections M Y.f) {d : ℕ}
    (hd : Scheme.Modules.geomFibreH0Finrank X.f L κ (RingHom.id κ) = d) {φ : Hom X Y} {m : ℕ}
    (hm : Mult (cl L hL) (cl M hM) φ m) : hZero L M φ ≤ d * (1 + m) ^ g := by
  have := smoothOfRelativeDimension_structureMap X
  obtain ⟨𝒰, -⟩ := AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq κ X.f X.bundle g
  have hN := inv_tensor hL (invertible_pullback (Hom.m φ) hM)
  have hCI : Scheme.Modules.ClosedImmersionBySections (L ⊗ pb (Hom.m φ) M) X.f := by
    obtain ⟨N, 𝔓, -⟩ := id hv'
    obtain ⟨𝔓', -, -⟩ :=
      Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq (Hom.m φ) 𝔓
    exact hv.tensor_of_projPresentation_monoidalV2 (Hom.over φ ▸ 𝔓')
  have c1 : chi X 𝒰 _ = hZero L M φ := eulerChar_eq_geomFibreH0Finrank X 𝒰 hN hCI
  have p1 : 0 < hZero L M φ := X.bundle.geomFibreH0Finrank_pos_of_closedImmersionBySections _ _ hN hCI κ _
  have p2 : 0 < d := hd ▸ X.bundle.geomFibreH0Finrank_pos_of_closedImmersionBySections _ _ hL hv κ _
  have c2 : ∀ n, chi X 𝒰 (tp L n) = (d * n ^ g : ℕ) := fun n => by
    rw [eulerChar_tensorPower X 𝒰 hL, eulerChar_eq_geomFibreH0Finrank X 𝒰 hL hv, hd]; push_cast; rfl
  have k1 : ∀ {T : SmallScheme₄} {t : T ⟶ Sp κ} (y x : X.Pt t),
      bil (cl _ hN) y x = (1 + m) • bil (cl L hL) y x := fun {T t} y x => by
    rw [cl_tensor hL (invertible_pullback _ hM), cl_pullback₂ _ hM, bil_add, bil_picPullback_eq_bil_app, hm T t y x, add_smul, one_smul]
  have := chi_le X 𝒰 hN (invertible_tensorPower hL (1 + m)) (by rw [c1]; exact_mod_cast p1.ne') (by rw [c2]; positivity)
    fun T t x hx y => by
      have h2 := hx T (𝟙 T) (Pt.res X (𝟙 T) rfl y)
      rw [← picPullback_bil_eq_bil_res, picPullback_id] at h2
      rw [cl_tensorPower hL, bil_nsmul, ← k1, h2]
  rw [c1, c2] at this
  exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R]
theorem exists_objBaseChange_of_pt_eq (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (S : MiddleDegreeVanishing.SG.Mod i R) {T T' : Type} [CommRing T] [CommRing T'] (s : R →+* T) (ψ : T →+* T')
    (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T') (h : S.pt (ψ.comp s) u' = spm ψ ≫ S.pt s u) : ∃ a, IsNaiveBaseChangeMorphism ψ u u' a := by
  obtain ⟨v, a, ha⟩ := (ob k D T T' ψ).1 i u
  obtain ⟨θ, hθ⟩ := IsNaiveBaseChangeMorphism.iso_iff.1 ((S.pt_iff _ u' v).1 (h.trans (S.pt_bc s ψ u v a ha).symm))
  have hab : IsNaiveBaseChangeMorphism ψ u v a := ⟨⟨ha.1, _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso ha.2.2.1, ha.2.2.2.1⟩, ha.2.1, ha.2.2.2.2⟩
  exact ⟨_, hab.comp hθ (RingHom.id_comp _)⟩
section
variable {B : SmallScheme₄} (S : MiddleDegreeVanishing.SG.Mod i R) (c : B ⟶ S.M) {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T'']
def strOf (x : Sp T ⟶ B) : R →+* T := rm (x ≫ c ≫ S.π)
theorem sOf_w (x : Sp T ⟶ B) : spm (strOf S c x) = x ≫ c ≫ S.π := specMap_ringHomOfSpec _
theorem sOf_comp (ψ : T →+* T') {x : Sp T ⟶ B} {x' : Sp T' ⟶ B} (h : spm ψ ≫ x = x') :
    strOf S c x' = ψ.comp (strOf S c x) :=
  eq_of_specMap_eq₄ (by rw [_root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, sOf_w, sOf_w, ← h, Category.assoc])
theorem ex_obj (x : Sp T ⟶ B) : ∃ w, S.pt (strOf S c x) w = x ≫ c :=
  S.pt_surj (strOf S c x) (x ≫ c) (by rw [Category.assoc, sOf_w])
def objOf (x : Sp T ⟶ B) : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T := (ex_obj S c x).choose
theorem wOf_pt (x : Sp T ⟶ B) : S.pt (strOf S c x) (objOf S c x) = x ≫ c := (ex_obj S c x).choose_spec
variable {S c}
theorem exists_objBaseChange_objOf (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (ψ : T →+* T') {x : Sp T ⟶ B} {x' : Sp T' ⟶ B} (h : spm ψ ≫ x = x') :
    ∃ a, IsNaiveBaseChangeMorphism ψ (objOf S c x) (objOf S c x') a :=
  exists_objBaseChange_of_pt_eq ob S (strOf S c x) ψ _ _ (by rw [← sOf_comp S c ψ h, wOf_pt, wOf_pt, ← h, Category.assoc])
def wCmp (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (ψ : T →+* T') {x : Sp T ⟶ B} {x' : Sp T' ⟶ B} (h : spm ψ ≫ x = x') :
    (objOf S c x').X.A ⟶ (objOf S c x).X.A := (exists_objBaseChange_objOf ob ψ h).choose
theorem objBaseChange_objOf_comparison (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (ψ : T →+* T') {x : Sp T ⟶ B} {x' : Sp T' ⟶ B} (h : spm ψ ≫ x = x') :
    IsNaiveBaseChangeMorphism ψ (objOf S c x) (objOf S c x') (wCmp ob ψ h) := (exists_objBaseChange_objOf ob ψ h).choose_spec
theorem isUnit_level_of_ringHom₂ (un : IsUnit (i.n : R)) (s : R →+* T) : IsUnit (i.n : T) := by
  simpa using un.map s
variable (S c) in
def wSys (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (un : IsUnit (i.n : R)) : Sys B D.g (i.t ^ D.g - 1 + 1) where
  X x := (objOf S c x).X
  L x := (objOf S c x).u.pol
  inv x := (objOf S c x).u.pol_isInvertible
  va x := (objOf S c x).u.pol_veryAmple
  h0 x := (objOf S c x).u.pol_finrank
  gm ψ _ _ h := wCmp ob ψ h
  bc ψ _ _ h := (objBaseChange_objOf_comparison ob ψ h).b.bc
  localIso ψ _ _ h := (objBaseChange_objOf_comparison ob ψ h).b.li
  gm_id {_ _ x} h := (objBaseChange_objOf_comparison ob _ h).b.uniq i.hn (isUnit_level_of_ringHom₂ un (strOf S c x)) (BCL.refl _)
  gm_comp ψ ψ' _ _ x'' h h' h'' := ((objBaseChange_objOf_comparison ob ψ h).b.comp (objBaseChange_objOf_comparison ob ψ' h').b rfl).uniq i.hn
    (isUnit_level_of_ringHom₂ un (strOf S c x'')) (objBaseChange_objOf_comparison ob _ h'').b
end
end MiddleDegreeVanishing.GlobalSectionsBound
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace MiddleDegreeVanishing.MultiplierGluing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md MiddleDegreeVanishing.AbelianHomFunctor MiddleDegreeVanishing.MultiplierConditionClosed
variable {R : Type} [CommRing R] {g d d' : ℕ}
theorem multiplier_baseChange₃ {S : Type} [CommRing S] {φ : R →+* S} {X Y : AbS R g} {X' Y' : AbS S g} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC φ X X' gX) (hY : IsBC φ Y Y' gY) {c : Pic X.A} {c' : Pic Y.A} {e : Pic X'.A}
    {e' : Pic Y'.A} (hd : pbc gX c - e ∈ Loc X'.f) (hd' : pbc gY c' - e' ∈ Loc Y'.f) {f : Hom X Y}
    {f' : Hom X' Y'} (ef : Hom.m f' ≫ gY = gX ≫ Hom.m f) {m : ℕ} (h : Mult c c' f m) : Mult e e' f' m := by
  rw [mult_iff hX hY hd hd' ef m]
  have h0 : multCl c c' f m = 0 := trivOn_id ((mult_iff (IsBC.id X) (IsBC.id Y) (d := c) (d' := c')
    (by simp [picPullback_id]) (by simp [picPullback_id]) (f' := f) (by simp) m).1 h)
  intro T t t' _ x y
  rw [h0, map_zero]
def MultiplierHomFunctor₂ {S : SmallScheme₄} (bh : HomBaseChange) (Y : Sys S g d) (Y' : Sys S g d') (m : ℕ) : Fn S :=
  (HomomorphismFunctor bh Y Y').sub (fun {_ _ x} (φ : Hom (Y.X x) (Y'.X x)) => Mult (cl _ (Y.inv x)) (cl _ (Y'.inv x)) φ m)
    fun ψ _ _ h a ha => multiplier_baseChange₃ (Y.bc ψ h) (Y'.bc ψ h) (Y.localIso ψ h) (Y'.localIso ψ h) (baseChangeHom_comm bh _ _ a) ha
theorem mult_fin (bh : HomBaseChange) [IsNoetherianRing R] (Y : Sys (Sp R) g d) (Y' : Sys (Sp R) g d') (m : ℕ) :
    FinRep (MultiplierHomFunctor₂ bh Y Y' m) := by
  obtain ⟨P, hP, hfin, hbd⟩ := hom_fin bh Y Y' (d * (1 + m) ^ g)
  have bd : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ Sp R} (p : (MultiplierHomFunctor₂ bh Y Y' m).obj x), P (s := x) p.1 :=
    fun {T _ x} p => hbd x p.1 fun κ _ _ ψ => GlobalSectionsBound.hh2_le (Y.inv _) (Y'.inv _) (Y.va _) (Y'.va _)
      (Y.h0 _ κ (RingHom.id κ)) (multiplier_baseChange₃ (Y.bc ψ rfl) (Y'.bc ψ rfl) (Y.localIso ψ rfl) (Y'.localIso ψ rfl)
        (baseChangeHom_comm bh _ _ p.1) p.2)
  refine hfin.closed (G' := MultiplierHomFunctor₂ bh Y Y' m) (fun p => ⟨p.1, bd p⟩)
    (fun _ _ _ _ _ => rfl) (fun p p' e => Subtype.ext (Subtype.mk.inj e)) fun {T _ x} q => ?_
  obtain ⟨I, hI⟩ := exists_ideal (isBirigidified_multCl (cl _ (Y.inv x)) (cl _ (Y'.inv x)) q.1 m)
  refine ⟨I, fun {T' _} ψ x' h => ?_⟩
  rw [← hI T' ψ, ← mult_iff (Y.bc ψ h) (Y'.bc ψ h) (Y.localIso ψ h) (Y'.localIso ψ h) (baseChangeHom_comm bh _ _ q.1) m]
  constructor
  · rintro ⟨b, hb⟩
    have e : b.1 = bcHom bh (Y.bc ψ h) (Y'.bc ψ h) q.1 := congrArg Subtype.val hb
    exact e ▸ b.2
  · intro hm
    exact ⟨⟨bcHom bh (Y.bc ψ h) (Y'.bc ψ h) q.1, hm⟩, rfl⟩
theorem factor' {M : SmallScheme₄} [IsNoetherianRing R] (π : M ⟶ Sp R) [LocallyOfFinitePresentation π] {T : Type}
    [CommRing T] (x : Sp T ⟶ M) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (σ : Sp T ⟶ Sp A) (y : Sp A ⟶ M), σ ≫ y = x := by
  let _ := (rm (x ≫ π)).toAlgebra
  obtain ⟨hc⟩ := FGSubalgebra.nonempty_isLimit_specCone R T
  obtain ⟨A, y, hy, -⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (FGSubalgebra.specDiagram R T) (FGSubalgebra.specOver R T) π _ hc x
    ((FGSubalgebra.specCone_π_comp_specOver R T).trans (congrArg _ (specMap_ringHomOfSpec (x ≫ π))))
  have : Algebra.FiniteType R A.unop.1 := (Subalgebra.fg_iff_finiteType _).1 A.unop.2
  exact ⟨A.unop.1, inferInstance, Algebra.FiniteType.isNoetherianRing R _, _, y, hy⟩
theorem mult_glue (bh : HomBaseChange) [IsNoetherianRing R] {M : SmallScheme₄} (π : M ⟶ Sp R) [LocallyOfFinitePresentation π]
    (Y : Sys M g d) (Y' : Sys M g d') (m : ℕ) : FinRep (MultiplierHomFunctor₂ bh Y Y' m) :=
  glue _ fun T _ x => by
    obtain ⟨A, _, _, σ, y, rfl⟩ := factor' π x
    exact FinRep.loc_loc (G := MultiplierHomFunctor₂ bh Y Y' m) (mult_fin bh (Y.loc y) (Y'.loc y) m) σ
end MiddleDegreeVanishing.MultiplierGluing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.HomomorphismTransport
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl MiddleDegreeVanishing.SG.Md MiddleDegreeVanishing.AbelianHomFunctor MiddleDegreeVanishing.GlobalSectionsBound MiddleDegreeVanishing.MultiplierGluing
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i i' : MiddleDegreeVanishing.SG.Lev D}
variable {T T' : Type} [CommRing T] [CommRing T']
theorem naiveBaseChange_of_objBaseChange {σ : T →+* T'} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A} (h : IsNaiveBaseChangeMorphism σ u v g) :
    HeckeCorrespondence.IsBaseChangeUpToBundles σ u v g :=
  ⟨h.b.bc, h.ι, (locIso_iff _ (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).2 h.b.li, h.b.P, h.Q⟩
theorem objBaseChange_of_naiveBaseChange {σ : T →+* T'} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A}
    (h : HeckeCorrespondence.IsBaseChangeUpToBundles σ u v g) : IsNaiveBaseChangeMorphism σ u v g :=
  ⟨⟨h.1, (locIso_iff _ (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).1 h.2.2.1, h.2.2.2.1⟩, h.2.1,
    h.2.2.2.2⟩
theorem objBaseChange_cancel₂ {σ : T →+* T'} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {v₀ v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T'} {a : v₀.X.A ⟶ u.X.A}
    {c : v.X.A ⟶ u.X.A} (h : IsNaiveBaseChangeMorphism σ u v₀ a) (h' : IsNaiveBaseChangeMorphism σ u v c) : ∃ b, b ≫ a = c ∧ IsNaiveBaseChangeMorphism (RingHom.id T') v₀ v b := by
  obtain ⟨b, e, hb⟩ := h.b.cancel h'.b (RingHom.id_comp σ)
  obtain ⟨-, w, -⟩ := isBaseChange_id_iff.1 hb.bc
  refine ⟨b, e, hb, fun d => h.b.bc.pb.hom_ext ?_ ?_, fun j => h.b.bc.pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc, e, h'.ι, Category.assoc, h.ι, ← Category.assoc, e]
  · rw [Category.assoc, w, Category.assoc, Hom.over (End.h (v₀.ι d)), w, Hom.over (End.h (v.ι d))]
  · rw [Category.assoc, e, h'.Q, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp, h.Q]
  · rw [Category.assoc, w, (v.Q j).2, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp, (v₀.Q j).2]
theorem pt_comp_of_objBaseChange {R : Type} [CommRing R] (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (S : MiddleDegreeVanishing.SG.Mod i R) (s : R →+* T) {σ : T →+* T'}
    {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T'} {g : v.X.A ⟶ u.X.A} (h : IsNaiveBaseChangeMorphism σ u v g) :
    S.pt (σ.comp s) v = spm σ ≫ S.pt s u := by
  obtain ⟨v₀, a, ha⟩ := (ob k D T T' σ).1 i u
  have hab : IsNaiveBaseChangeMorphism σ u v₀ a := ⟨⟨ha.1, _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso ha.2.2.1, ha.2.2.2.1⟩, ha.2.1, ha.2.2.2.2⟩
  obtain ⟨b, -, hb⟩ := objBaseChange_cancel₂ hab h
  exact ((S.pt_iff _ v v₀).2 (IsNaiveBaseChangeMorphism.iso_iff.2 ⟨b, hb⟩)).trans (S.pt_bc s σ u v₀ a ha)
theorem objBaseChange_id_inverse₂ (hu : IsUnit (i.n : T)) {u v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {g : v.X.A ⟶ u.X.A} {b : u.X.A ⟶ v.X.A}
    (hg : IsNaiveBaseChangeMorphism (RingHom.id T) u v g) (hb : IsNaiveBaseChangeMorphism (RingHom.id T) v u b) : b ≫ g = 𝟙 _ ∧ g ≫ b = 𝟙 _ :=
  ⟨(hg.comp hb (RingHom.id_comp _)).b.uniq i.hn hu (_root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.refl _),
    (hb.comp hg (RingHom.id_comp _)).b.uniq i.hn hu (_root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.refl _)⟩
theorem transport (bh : HomBaseChange) (hu : IsUnit (i.n : T)) (hu' : IsUnit (i'.n : T)) {u v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T}
    {u' v' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} (hg : IsNaiveBaseChangeMorphism (RingHom.id T) u v g)
    (hg' : IsNaiveBaseChangeMorphism (RingHom.id T) u' v' g') (a : Hom v.X v'.X) : ∃ φ : Hom u.X u'.X, Hom.m a ≫ g' = g ≫ Hom.m φ := by
  obtain ⟨b, hb⟩ := hg.symm
  obtain ⟨b', hb'⟩ := hg'.symm
  obtain ⟨e1, e2⟩ := objBaseChange_id_inverse₂ hu hg hb
  obtain ⟨e3, -⟩ := objBaseChange_id_inverse₂ hu' hg' hb'
  refine ⟨bcHom bh hb.b.bc hb'.b.bc a, ?_⟩
  have h := baseChangeHom_comm bh hb.b.bc hb'.b.bc a
  have h2 : Hom.m (bcHom bh hb.b.bc hb'.b.bc a) = b ≫ Hom.m a ≫ g' := by
    rw [← Category.assoc, ← h, Category.assoc, e3, Category.comp_id]
  rw [h2, ← Category.assoc, e2, Category.id_comp]
section
variable {R : Type} [CommRing R] (P : HeckeCorrespondence.ModuliHomProperty i i' R) (hP : HeckeCorrespondence.ModuliHomProperty.Closed P)
include hP
theorem trans_P [IsNoetherianRing T] (s : R →+* T) {u v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {u' v' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T}
    {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} (hg : IsNaiveBaseChangeMorphism (RingHom.id T) u v g) (hg' : IsNaiveBaseChangeMorphism (RingHom.id T) u' v' g')
    {φ : Hom u.X u'.X} {φ' : Hom v.X v'.X} (e : Hom.m φ' ≫ g' = g ≫ Hom.m φ) :
    P T s u u' φ ↔ P T s v v' φ' := by
  obtain ⟨J, hJ⟩ := hP T s u u' φ
  have e1 := hJ T (RingHom.id T) u u' (𝟙 _) (𝟙 _) φ (naiveBaseChange_of_objBaseChange (IsNaiveBaseChangeMorphism.refl u)) (naiveBaseChange_of_objBaseChange (IsNaiveBaseChangeMorphism.refl u')) (by simp)
  have e2 := hJ T (RingHom.id T) v v' g g' φ' (naiveBaseChange_of_objBaseChange hg) (naiveBaseChange_of_objBaseChange hg') e
  rw [RingHom.id_comp] at e1 e2
  exact e1.trans e2.symm
end
end MiddleDegreeVanishing.HomomorphismTransport
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.BaseProductRelation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl MiddleDegreeVanishing.SG.Md MiddleDegreeVanishing.AbelianHomFunctor MiddleDegreeVanishing.GlobalSectionsBound MiddleDegreeVanishing.MultiplierGluing MiddleDegreeVanishing.HomomorphismTransport
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i i' : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R]
variable {T T' : Type} [CommRing T] [CommRing T']
variable (S : MiddleDegreeVanishing.SG.Mod i R) (S' : MiddleDegreeVanishing.SG.Mod i' R)
abbrev BaseProd : SmallScheme₄ := pullback S'.π S.π
abbrev prjTwo : BaseProd S S' ⟶ S.M := pullback.snd _ _
abbrev prjTwo' : BaseProd S S' ⟶ S'.M := pullback.fst _ _
def ptPair (s : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T) : Sp T ⟶ BaseProd S S' :=
  pullback.lift (S'.pt s u') (S.pt s u) (by rw [S'.pt_over, S.pt_over])
variable {S S'}
theorem ptPair_comp_fst (s : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T) : ptPair S S' s u u' ≫ prjTwo S S' = S.pt s u :=
  pullback.lift_snd _ _ _
theorem ptPair_comp_snd (s : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T) :
    ptPair S S' s u u' ≫ prjTwo' S S' = S'.pt s u' := pullback.lift_fst _ _ _
theorem strOf_ptPair (s : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T) :
    strOf S (prjTwo S S') (ptPair S S' s u u') = s :=
  _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by rw [sOf_w, ← Category.assoc, ptPair_comp_fst, S.pt_over])
theorem sOf_xs' (s : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T) :
    strOf S' (prjTwo' S S') (ptPair S S' s u u') = s :=
  _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by rw [sOf_w, ← Category.assoc, ptPair_comp_snd, S'.pt_over])
theorem sOf_eq (x : Sp T ⟶ BaseProd S S') : strOf S' (prjTwo' S S') x = strOf S (prjTwo S S') x :=
  _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by rw [sOf_w, sOf_w, pullback.condition])
theorem exists_objBaseChange_ptPair_fst (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (s : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T) :
    ∃ g, IsNaiveBaseChangeMorphism (RingHom.id T) u (objOf S (prjTwo S S') (ptPair S S' s u u')) g :=
  exists_objBaseChange_of_pt_eq ob S s (RingHom.id T) _ _ (by
    rw [RingHom.id_comp, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp]
    have := wOf_pt S (prjTwo S S') (ptPair S S' s u u')
    rwa [strOf_ptPair, ptPair_comp_fst] at this)
theorem exists_objBaseChange_ptPair_snd (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (s : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T) :
    ∃ g, IsNaiveBaseChangeMorphism (RingHom.id T) u' (objOf S' (prjTwo' S S') (ptPair S S' s u u')) g :=
  exists_objBaseChange_of_pt_eq ob S' s (RingHom.id T) _ _ (by
    rw [RingHom.id_comp, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp]
    have := wOf_pt S' (prjTwo' S S') (ptPair S S' s u u')
    rwa [sOf_xs', ptPair_comp_snd] at this)
variable (S S') (ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (bh : HomBaseChange) (un : IsUnit (i.n : R)) (un' : IsUnit (i'.n : R)) (m : ℕ)
abbrev HomFun : _root_.UnitaryShimuraModels.Md.Fn (BaseProd S S') :=
  MultiplierHomFunctor₂ bh (wSys S (prjTwo S S') ob un) (wSys S' (prjTwo' S S') ob un') m
variable {S S' ob bh un un' m}
def IsHomUpToComparison {x : Sp T ⟶ BaseProd S S'} (a : (HomFun S S' ob bh un un' m).obj x) {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T}
    (φ : Hom u.X u'.X) : Prop :=
  ∃ g g', IsNaiveBaseChangeMorphism (RingHom.id T) u (objOf S (prjTwo S S') x) g ∧ IsNaiveBaseChangeMorphism (RingHom.id T) u' (objOf S' (prjTwo' S S') x) g' ∧
    Hom.m (a.1 : Hom (objOf S (prjTwo S S') x).X (objOf S' (prjTwo' S S') x).X) ≫ g' = g ≫ Hom.m φ
theorem rel_ex (s : R →+* T) {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T} (φ : Hom u.X u'.X)
    (hm : Mult (HeckeCorrespondence.pcl u) (HeckeCorrespondence.pcl u') φ m) :
    ∃ a : (HomFun S S' ob bh un un' m).obj (ptPair S S' s u u'), IsHomUpToComparison a φ := by
  obtain ⟨g, hg⟩ := exists_objBaseChange_ptPair_fst (S := S) (S' := S') ob s u u'
  obtain ⟨g', hg'⟩ := exists_objBaseChange_ptPair_snd (S := S) (S' := S') ob s u u'
  exact ⟨⟨bcHom bh hg.b.bc hg'.b.bc φ, multiplier_baseChange₃ hg.b.bc hg'.b.bc hg.b.li hg'.b.li (baseChangeHom_comm bh _ _ φ) hm⟩,
    g, g', hg, hg', baseChangeHom_comm bh _ _ φ⟩
theorem rel_surj (s : R →+* T) {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T}
    (a : (HomFun S S' ob bh un un' m).obj (ptPair S S' s u u')) : ∃ φ : Hom u.X u'.X, IsHomUpToComparison a φ := by
  obtain ⟨g, hg⟩ := exists_objBaseChange_ptPair_fst (S := S) (S' := S') ob s u u'
  obtain ⟨g', hg'⟩ := exists_objBaseChange_ptPair_snd (S := S) (S' := S') ob s u u'
  obtain ⟨φ, e⟩ := transport bh (isUnit_level_of_ringHom₂ un s) (isUnit_level_of_ringHom₂ un' s) hg hg' a.1
  exact ⟨φ, g, g', hg, hg', e⟩
theorem rel_uniq (s : R →+* T) {x : Sp T ⟶ BaseProd S S'} {a b : (HomFun S S' ob bh un un' m).obj x}
    {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T} {φ ψ : Hom u.X u'.X} (ha : IsHomUpToComparison a φ) (hb : IsHomUpToComparison b ψ) :
    a = b ↔ φ = ψ := by
  obtain ⟨g, g', hg, hg', e⟩ := ha
  obtain ⟨c, c', hc, hc', e'⟩ := hb
  obtain rfl : g = c := hg.b.uniq i.hn (isUnit_level_of_ringHom₂ un s) hc.b
  obtain rfl : g' = c' := hg'.b.uniq i'.hn (isUnit_level_of_ringHom₂ un' s) hc'.b
  have := (isBaseChange_id_iff.1 hg.b.bc).1
  constructor
  · rintro rfl
    exact Hom.ext' ((cancel_epi g).1 (e.symm.trans e'))
  · rintro rfl
    exact Subtype.ext (hom_ext hg'.b.bc (e.trans e'.symm))
theorem rel_P (P : HeckeCorrespondence.ModuliHomProperty i i' R) (hP : HeckeCorrespondence.ModuliHomProperty.Closed P) [IsNoetherianRing T] (s : R →+* T) {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T}
    {u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T} {φ : Hom u.X u'.X} {a : (HomFun S S' ob bh un un' m).obj (ptPair S S' s u u')} (h : IsHomUpToComparison a φ) :
    P T s u u' φ ↔ P T (strOf S (prjTwo S S') (ptPair S S' s u u')) _ _ (a.1 : Hom (objOf S (prjTwo S S') (ptPair S S' s u u')).X
      (objOf S' (prjTwo' S S') (ptPair S S' s u u')).X) := by
  obtain ⟨g, g', hg, hg', e⟩ := h
  rw [strOf_ptPair]
  exact trans_P P hP s hg hg' e
theorem map_eq_of_isHomUpToComparison (s : R →+* T) {σ : T →+* T'} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T} {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T'}
    {v' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T'} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} (hg : IsNaiveBaseChangeMorphism σ u v g) (hg' : IsNaiveBaseChangeMorphism σ u' v' g')
    {φ : Hom u.X u'.X} {φ' : Hom v.X v'.X} (e : Hom.m φ' ≫ g' = g ≫ Hom.m φ) {x : Sp T ⟶ BaseProd S S'}
    {x' : Sp T' ⟶ BaseProd S S'} (h : spm σ ≫ x = x') {a : (HomFun S S' ob bh un un' m).obj x}
    {b : (HomFun S S' ob bh un un' m).obj x'} (ha : IsHomUpToComparison a φ) (hb : IsHomUpToComparison b φ') :
    (HomFun S S' ob bh un un' m).map σ h a = b := by
  obtain ⟨p, p', hp, hp', ep⟩ := ha
  obtain ⟨q, q', hq, hq', eq⟩ := hb
  have n1 := (hg.comp hq (RingHom.id_comp _))
  have n2 := (hp.comp (objBaseChange_objOf_comparison ob σ h) (RingHom.comp_id _))
  have n1' := (hg'.comp hq' (RingHom.id_comp _))
  have n2' := (hp'.comp (objBaseChange_objOf_comparison ob σ h) (RingHom.comp_id _))
  have e1 := n1.b.uniq i.hn (isUnit_level_of_ringHom₂ un (σ.comp s)) n2.b
  have e2 := n1'.b.uniq i'.hn (isUnit_level_of_ringHom₂ un' (σ.comp s)) n2'.b
  refine Subtype.ext (hom_ext n1'.b.bc ?_)
  have h0 := baseChangeHom_comm bh (objBaseChange_objOf_comparison (S := S) (c := prjTwo S S') ob σ h).b.bc (objBaseChange_objOf_comparison (S := S') (c := prjTwo' S S') ob σ h).b.bc a.1
  rw [e2]
  show _ ≫ wCmp ob σ h ≫ p' = _
  rw [← Category.assoc]
  erw [h0]
  have l : (wCmp ob σ h ≫ Hom.m (a.1 : Hom (objOf S (prjTwo S S') x).X (objOf S' (prjTwo' S S') x).X)) ≫ p' =
      (q ≫ g) ≫ Hom.m φ :=
    (Category.assoc _ _ _).trans ((congrArg (wCmp ob σ h ≫ ·) ep).trans ((Category.assoc _ _ _).symm.trans
      (by rw [e1])))
  refine l.trans ?_
  have r : Hom.m (b.1 : Hom (objOf S (prjTwo S S') x').X (objOf S' (prjTwo' S S') x').X) ≫ q' ≫ g' = (q ≫ g) ≫ Hom.m φ := by
    rw [← Category.assoc, eq]
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) e).trans (Category.assoc _ _ _).symm)
  rw [← e2]
  exact r.symm
end MiddleDegreeVanishing.BaseProductRelation
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl MiddleDegreeVanishing.SG.Md MiddleDegreeVanishing.AbelianHomFunctor MiddleDegreeVanishing.GlobalSectionsBound MiddleDegreeVanishing.MultiplierGluing MiddleDegreeVanishing.HomomorphismTransport MiddleDegreeVanishing.BaseProductRelation
theorem closed_homProperty_representable_finite : HomRep := by
  intro k _ _ D i i' R _ _ S S' m P hm ht un un' unt hP hM
  have ob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility := MiddleDegreeVanishing.SG.objectBaseChange_of_baseChange bcEx_holds bcHom_holds
  have bh : HomBaseChange := bcHom_holds
  obtain ⟨_, _, _, _, hf, hj, hq, e⟩ := S.qp
  obtain ⟨_, _, _, _, hf', hj', hq', e'⟩ := S'.qp
  haveI : LocallyOfFiniteType S.π := by rw [← e]; infer_instance
  haveI : LocallyOfFiniteType S'.π := by rw [← e']; infer_instance
  haveI : LocallyOfFiniteType (prjTwo S S' ≫ S.π) := inferInstance
  haveI : LocallyOfFinitePresentation (prjTwo S S' ≫ S.π) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  obtain ⟨Z₀, ζ, hζ, ⟨r⟩⟩ := mult_glue bh (prjTwo S S' ≫ S.π) (wSys S (prjTwo S S') ob un) (wSys S' (prjTwo' S S') ob un') m
  haveI := hζ
  haveI : LocallyOfFiniteType (ζ ≫ prjTwo S S' ≫ S.π) := inferInstance
  haveI : IsLocallyNoetherian Z₀ := LocallyOfFiniteType.isLocallyNoetherian (ζ ≫ prjTwo S S' ≫ S.π)
  let G := HomFun S S' ob bh un un' m
  let Px : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ BaseProd S S'}, G.obj x → Prop := fun {T _ x} a =>
    P T (strOf S (prjTwo S S') x) _ _ (a.1 : Hom (objOf S (prjTwo S S') x).X (objOf S' (prjTwo' S S') x).X)
  let Q : ∀ {T : Type} [CommRing T], (Sp T ⟶ Z₀) → Prop := fun {T _} z => Px (r.surj z rfl).choose
  have Q_pt : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ BaseProd S S'} (a : G.obj x), Q (r.pt a) ↔ Px a := by
    intro T _ x a
    have key : ∀ {x₁ : Sp T ⟶ BaseProd S S'} (e : x₁ = x) (a₁ : G.obj x₁), r.pt a₁ = r.pt a → (Px a₁ ↔ Px a) := by
      rintro _ rfl a₁ h; rw [r.inj _ _ h]
    exact key (r.ovr a) _ (r.surj (r.pt a) rfl).choose_spec
  have map_P : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] {x : Sp T ⟶ BaseProd S S'} (a : G.obj x),
      ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) {x' : Sp A ⟶ BaseProd S S'} (h : spm σ ≫ x = x'),
        Px (G.map σ h a) ↔ J ≤ RingHom.ker σ := by
    intro T _ _ x a
    obtain ⟨J, hJ⟩ := hP T (strOf S (prjTwo S S') x) _ _ (a.1 : Hom (objOf S (prjTwo S S') x).X (objOf S' (prjTwo' S S') x).X)
    refine ⟨J, fun A _ σ x' h => ?_⟩
    have := hJ A σ _ _ (wCmp ob σ h) (wCmp ob σ h)
      ((G.map σ h a).1 : Hom (objOf S (prjTwo S S') x').X (objOf S' (prjTwo' S S') x').X)
      (naiveBaseChange_of_objBaseChange (objBaseChange_objOf_comparison ob σ h)) (naiveBaseChange_of_objBaseChange (objBaseChange_objOf_comparison ob σ h)) (baseChangeHom_comm bh _ _ a.1)
    rw [← sOf_comp S (prjTwo S S') σ h] at this
    exact this
  have hQ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z₀), ∃ J : Ideal T,
      ∀ (A : Type) [CommRing A] (σ : T →+* A), Q (spm σ ≫ z) ↔ J ≤ RingHom.ker σ := fun z => by
    obtain ⟨a, ha⟩ := r.surj z rfl
    obtain ⟨J, hJ⟩ := map_P a
    refine ⟨J, fun A _ σ => ?_⟩
    have e : r.pt (G.map σ (Category.assoc _ _ _).symm a) = spm σ ≫ z := by rw [r.nat, ha]
    rw [← e, Q_pt]
    exact hJ A σ _
  obtain ⟨H, ι, hι, hcut⟩ := IdealCutOutCondition.cutOut (fun z => Q z) hQ
  have ex : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T}
      {u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T} (φ : Hom u.X u'.X), P T s u u' φ →
      ∃ (a : G.obj (ptPair S S' s u u')) (y : Sp T ⟶ H), y ≫ ι = r.pt a ∧ IsHomUpToComparison a φ := by
    intro T _ _ s u u' φ h
    obtain ⟨a, ha⟩ := rel_ex (S := S) (S' := S') (ob := ob) (bh := bh) (un := un) (un' := un') s φ (hM T s u u' φ h)
    obtain ⟨y, hy⟩ := (hcut (r.pt a)).2 ((Q_pt a).2 ((rel_P P hP s ha).1 h))
    exact ⟨a, y, hy, ha⟩
  choose aF yF hy hrel using @ex
  have ov : (ι ≫ ζ ≫ prjTwo' S S') ≫ S'.π = (ι ≫ ζ ≫ prjTwo S S') ≫ S.π := by
    simp only [Category.assoc]; rw [pullback.condition]
  refine ⟨⟨H, ι ≫ ζ ≫ prjTwo S S', ι ≫ ζ ≫ prjTwo' S S', ov, ?_, fun {T _ _} s {u u'} φ h => yF s φ h, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have : pullback.lift (ι ≫ ζ ≫ prjTwo' S S') (ι ≫ ζ ≫ prjTwo S S') ov = ι ≫ ζ := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
      · exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm
    rw [this]; infer_instance
  · intro T _ _ s u u' φ h
    rw [← Category.assoc, hy, ← Category.assoc, r.ovr, ptPair_comp_fst]
  · intro T _ _ s u u' φ h
    rw [← Category.assoc, hy, ← Category.assoc, r.ovr, ptPair_comp_snd]
  · intro T _ _ s u u' z h₂ h₁
    have e : (z ≫ ι) ≫ ζ = ptPair S S' s u u' := by
      apply pullback.hom_ext
      · rw [ptPair_comp_snd , Category.assoc, Category.assoc]; exact h₁
      · rw [ptPair_comp_fst, Category.assoc, Category.assoc]; exact h₂
    obtain ⟨a, ha⟩ := r.surj (z ≫ ι) e
    have hQa : Px a := (Q_pt a).1 (by rw [ha]; exact (hcut _).1 ⟨z, rfl⟩)
    obtain ⟨φ, hφ⟩ := rel_surj s a
    have hPφ : P T s u u' φ := (rel_P P hP s hφ).2 hQa
    refine ⟨φ, hPφ, (cancel_mono ι).1 ?_⟩
    rw [hy, ← ha, (rel_uniq (un := un) (un' := un') s (hrel s φ hPφ) hφ).2 rfl]
  · intro T _ _ s u u' φ φ' h h' e
    have : r.pt (aF s φ h) = r.pt (aF s φ' h') := by rw [← hy, ← hy, e]
    exact (rel_uniq (un := un) (un' := un') s (hrel s φ h) (hrel s φ' h')).1 (r.inj _ _ this)
  · intro T T' _ _ _ _ s σ u u' v v' φ φ' h h' g g' hg hg' e
    have nb := objBaseChange_of_naiveBaseChange hg
    have nb' := objBaseChange_of_naiveBaseChange hg'
    have hx : spm σ ≫ ptPair S S' s u u' = ptPair S S' (σ.comp s) v v' := by
      apply pullback.hom_ext
      · rw [Category.assoc, ptPair_comp_snd, ptPair_comp_snd, pt_comp_of_objBaseChange ob S' s nb']
      · rw [Category.assoc, ptPair_comp_fst, ptPair_comp_fst, pt_comp_of_objBaseChange ob S s nb]
    refine (cancel_mono ι).1 ?_
    rw [hy, Category.assoc, hy, ← r.nat σ hx]
    exact congrArg r.pt (map_eq_of_isHomUpToComparison s nb nb' e hx (hrel s φ h) (hrel (σ.comp s) φ' h')).symm
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
