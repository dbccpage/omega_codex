import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace SG.Md
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Md
export _root_.UnitaryShimuraModels.Md (PolarisedLocalBaseChange SmallPolarisedAbelianScheme em isBaseChange_id_iff specMap_ringHom_comp₂ specMap_ringHom_id₆)
open AbS Cl
variable {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {g d n : ℕ}
namespace BCL
open _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange
export _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange (comp refl)
variable {φ : T →+* T'} {ψ : T' →+* T''} {u : SmallPolarisedAbelianScheme g d n T} {u' : SmallPolarisedAbelianScheme g d n T'} {u'' : SmallPolarisedAbelianScheme g d n T''}
end BCL
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
structure IsNaiveBaseChangeMorphism (φ : T →+* T') (u : NaiveModuliObject₃ i T) (u' : NaiveModuliObject₃ i T') (gA : u'.X.A ⟶ u.X.A) : Prop where
  b : PolarisedLocalBaseChange φ u.u u'.u gA
  ι : ∀ b, em (u'.ι b) ≫ gA = gA ≫ em (u.ι b)
  Q : ∀ s, (u'.Q s).1 ≫ gA = spm φ ≫ (u.Q s).1
namespace IsNaiveBaseChangeMorphism
open _root_.UnitaryShimuraModels.Md.NaiveObjectLocalBaseChange
variable {φ : T →+* T'} {ψ : T' →+* T''} {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {u'' : NaiveModuliObject₃ i T''}
theorem refl (u : NaiveModuliObject₃ i T) : IsNaiveBaseChangeMorphism (RingHom.id T) u u (𝟙 _) :=
  ⟨PolarisedLocalBaseChange.refl _, fun _ => by simp, fun _ => by rw [specMap_ringHom_id₆]; simp⟩
theorem comp {a : u'.X.A ⟶ u.X.A} {b : u''.X.A ⟶ u'.X.A} (h : IsNaiveBaseChangeMorphism φ u u' a) (h' : IsNaiveBaseChangeMorphism ψ u' u'' b) {χ : T →+* T''}
    (e : ψ.comp φ = χ) : IsNaiveBaseChangeMorphism χ u u'' (b ≫ a) :=
  ⟨h.b.comp h'.b e, fun c => by rw [← Category.assoc, h'.ι, Category.assoc, h.ι, Category.assoc],
    fun j => by rw [← e, ← Category.assoc, h'.Q, Category.assoc, h.Q, specMap_ringHom_comp₂, Category.assoc]⟩
theorem symm {u v : NaiveModuliObject₃ i T} {a : v.X.A ⟶ u.X.A} (h : IsNaiveBaseChangeMorphism (RingHom.id T) u v a) :
    ∃ b, IsNaiveBaseChangeMorphism (RingHom.id T) v u b := by
  obtain ⟨b, e, hb⟩ := h.b.cancel (ψ := RingHom.id _) (PolarisedLocalBaseChange.refl u.u) (RingHom.id_comp _)
  have := (isBaseChange_id_iff.1 h.b.bc).1
  refine ⟨b, hb, fun c => ?_, fun j => ?_⟩
  · rw [← cancel_mono a, Category.assoc, Category.assoc, h.ι, e, ← Category.assoc, e]; simp
  · rw [← cancel_mono a, Category.assoc, Category.assoc, h.Q, e, specMap_ringHom_id₆]; simp
theorem iso_iff {u v : NaiveModuliObject₃ i T} : u.Iso v ↔ ∃ θ, IsNaiveBaseChangeMorphism (RingHom.id T) v u θ := by
  constructor
  · rintro ⟨θ, h0, h1, h2, h3, h4⟩
    exact ⟨Hom.m θ, ⟨isBaseChange_id_iff.2 ⟨h0, Hom.over θ, θ.2⟩,
      (locIso_iff u.u.f (invertible_pullback _ v.u.pol_isInvertible) u.u.pol_isInvertible).1 h2,
      fun j => by rw [specMap_ringHom_id₆, Category.id_comp]; exact h3 j⟩, fun b => congrArg Hom.m (h1 b),
      fun j => by rw [specMap_ringHom_id₆, Category.id_comp]; exact h4 j⟩
  · rintro ⟨θ, h⟩
    obtain ⟨h0, w, hh⟩ := isBaseChange_id_iff.1 h.b.bc
    exact ⟨⟨⟨θ, w⟩, hh⟩, h0, fun b => Hom.ext' (h.ι b),
      (locIso_iff u.u.f (invertible_pullback _ v.u.pol_isInvertible) u.u.pol_isInvertible).2 h.b.li,
      fun j => (h.b.P j).trans (by rw [specMap_ringHom_id₆]; exact Category.id_comp _),
      fun j => (h.Q j).trans (by rw [specMap_ringHom_id₆]; exact Category.id_comp _)⟩
end IsNaiveBaseChangeMorphism
theorem iso_u {u v : NaiveModuliObject₃ i T} (h : u.Iso v) : u.u.Iso v.u := by
  obtain ⟨θ, h0, -, h2, h3, -⟩ := h
  exact ⟨@asIso _ _ _ _ (Hom.m θ) h0, Hom.over θ, fun t x y => congrArg Subtype.val (θ.2 t x y), h3, h2⟩
theorem nonempty_mod_baseChange {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : Mod i R) : Nonempty (Mod i R') := by
  obtain ⟨m, N, h, j, hh, hj, hq, e⟩ := M.qp
  let _ := ρ.toAlgebra
  let p := ProjSpace.map R R' m
  let π := pullback.snd h (pullback.fst j p) ≫ pullback.snd j p ≫ ProjSpace.π R' m
  have hp : IsPullback (pullback.fst h (pullback.fst j p)) π M.π (spm ρ) := by
    rw [← e]
    exact (IsPullback.of_hasPullback h _).paste_vert
      ((IsPullback.of_hasPullback j p).paste_vert (ProjSpace.isPullback_map R R' m))
  have w : ∀ {T : Type} [CommRing T] (s : R' →+* T) (u : NaiveModuliObject₃ i T), M.pt (s.comp ρ) u ≫ M.π = spm s ≫ spm ρ :=
    fun s u => by rw [M.pt_over, specMap_ringHom_comp₂]
  refine ⟨⟨_, π, ⟨m, _, pullback.snd h _, pullback.snd j p, inferInstance, inferInstance, inferInstance, rfl⟩,
    fun s u => hp.lift _ _ (w s u), fun s u => hp.lift_snd _ _ _, fun s x hx => ?_, fun s u u' => ?_,
    fun s φ u u' gA hb => ?_⟩⟩
  · obtain ⟨u, hu⟩ := M.pt_surj (s.comp ρ) (x ≫ pullback.fst _ _)
      (by rw [Category.assoc, hp.w, ← Category.assoc, hx, specMap_ringHom_comp₂])
    exact ⟨u, hp.hom_ext (by rw [hp.lift_fst, hu]) (by rw [hp.lift_snd, hx])⟩
  · rw [← M.pt_iff (s.comp ρ)]
    exact ⟨fun h => by simpa only [hp.lift_fst] using congrArg (· ≫ pullback.fst _ _) h,
      fun h => hp.hom_ext (by rw [hp.lift_fst, hp.lift_fst, h]) (by rw [hp.lift_snd, hp.lift_snd])⟩
  · refine hp.hom_ext ?_ ?_
    · rw [hp.lift_fst, Category.assoc, hp.lift_fst]; exact M.pt_bc (s.comp ρ) φ u u' gA hb
    · rw [hp.lift_snd, Category.assoc, hp.lift_snd, specMap_ringHom_comp₂]
end SG.Md

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS HomBaseChange IsogOf Sp ofPolarisedAbelianScheme spm)
namespace Md
open _root_.UnitaryShimuraModels.Md
export _root_.UnitaryShimuraModels.Md (PolarisedLocalBaseChange FinRep ActionTorsionFunctor Sys bcE endBaseChange_comp bcP torsion_nsmul_pointBaseChange_eq_zero pointBaseChange_comp cond_baseChange end_ext factor glue io nrm_iff pt_ext rm rosati_iff_isRosatiFamily specMap_ringHom_comp₂ specMap_ringHom_id₆ str_fin)
open AbS Cl PolarisedAbelianScheme
variable {k : Type} [Field k] [NumberField k] {D : Dat k} (i : Lev D)
theorem nonempty_mod_of_finiteType (bh : HomBaseChange) (io : IsogOf) (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (hn : IsUnit (i.n : R))
    (ht : IsUnit (i.t : R)) : Nonempty (Mod i R) := by
  have hd : i.t ^ D.g - 1 + 1 = i.t ^ D.g := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by have := i.ht; omega))
  obtain ⟨M, π, pt, hM, -, hqc, hlfp, -, qn, qι, hq, eq⟩ :=
    Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective D.g (i.t ^ D.g - 1) i.n (fun _ => i.t)
      (by simp [hd]) i.hn R hn (by rw [hd, Nat.cast_pow]; exact ht.pow _)
  have h0 : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ M), ∃ w, (pt T (x ≫ π) w).1 = x := fun x => by
    obtain ⟨w, hw⟩ := hM.pt_surjective _ (x ≫ π) ⟨x, rfl⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  choose w hw using @h0
  have un : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ M), IsUnit (i.n : T) := fun x => by
    simpa using hn.map (rm (x ≫ π))
  have h1 : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') (s : Sp T ⟶ Sp R) v {x' : Sp T' ⟶ M},
      spm ψ ≫ (pt T s v).1 = x' → ∃ a, PolarisedLocalBaseChange ψ v.val (w x').val a := by
    intro T T' _ _ ψ s v x' h
    obtain ⟨u', hu'⟩ := exists_isPullback ψ v.val
    have e := hM.pt_pullback T T' ψ s (x' ≫ π) (by rw [← h, Category.assoc, (pt T s v).2]) v
      ⟨u', thetaTypeLocally_of_isPullback _ ψ _ _ hu' v.prop⟩ hu'
    obtain ⟨θ, hθ⟩ := PolarisedLocalBaseChange.of_iso (hM.pt_injective T' (x' ≫ π) (w x') _ (Subtype.ext ((hw x').trans (e.trans h).symm)))
    obtain ⟨a, ha⟩ := PolarisedLocalBaseChange.polarisedLocalBaseChange_of_isPullback hu'
    exact ⟨_, ha.comp hθ (RingHom.id_comp _)⟩
  have h2 : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ M} {x' : Sp T' ⟶ M},
      spm ψ ≫ x = x' → ∃ a, PolarisedLocalBaseChange ψ (w x).val (w x').val a := fun ψ x x' h => h1 ψ _ (w x) (by rw [hw, h])
  choose gm hgm using @h2
  let Y : Sys M D.g (i.t ^ D.g - 1 + 1) :=
    { X := fun x => ofPolarisedAbelianScheme (w x).val, L := fun x => (w x).val.pol, inv := fun x => (w x).val.pol_isInvertible
      va := fun x => (w x).val.pol_veryAmple, h0 := fun x => (w x).val.pol_finrank
      gm := fun ψ _ _ h => gm ψ h, bc := fun ψ _ _ h => (hgm ψ h).bc, localIso := fun ψ _ _ h => (hgm ψ h).li
      gm_id := fun {_ _ x} h => (hgm _ h).uniq i.hn (un x) (PolarisedLocalBaseChange.refl _)
      gm_comp := fun ψ ψ' _ _ x'' h h' h'' => ((hgm ψ h).comp (hgm ψ' h') rfl).uniq i.hn (un x'') (hgm _ h'') }
  let F := ActionTorsionFunctor bh Y (D.a : D.O) i.r i.m
  obtain ⟨Z, ζ, hζ, ⟨r⟩⟩ := glue F fun T _ x => by
    obtain ⟨A, _, _, σ, y, rfl⟩ := factor π x
    exact FinRep.loc_loc (G := F) (str_fin bh io D.g_pos (Y.loc y) _ _ i.hm) σ
  let toN : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ M}, F.obj x → NaiveModuliObject₃ i T := fun {_ _ x} a =>
    ⟨(w x).val, (w x).prop, a.1.1, (nrm_iff _ _ (Y.inv x)).2 a.2.2, (rosati_iff_isRosatiFamily _ (Y.inv x)).2 a.2.1,
      fun j => (a.1.2 j).1, fun j => (a.1.2 j).2⟩
  have nb_map : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ M} {x' : Sp T' ⟶ M}
      (h : spm ψ ≫ x = x') (a : F.obj x), IsNaiveBaseChangeMorphism ψ (toN a) (toN (F.map ψ h a)) (gm ψ h) := fun ψ _ _ h a =>
    ⟨hgm ψ h, fun b => endBaseChange_comp bh (Y.bc ψ h) _, fun j => pointBaseChange_comp (Y.bc ψ h) _⟩
  have nb_uniq : ∀ {T T' : Type} [CommRing T] [CommRing T'] {ψ : T →+* T'} {u : NaiveModuliObject₃ i T} {x' : Sp T' ⟶ M}
      {a a' : F.obj x'} {g g'}, IsNaiveBaseChangeMorphism ψ u (toN a) g → IsNaiveBaseChangeMorphism ψ u (toN a') g' → a = a' := by
    intro T T' _ _ ψ u x' a a' g g' h h'
    obtain rfl : g = g' := h.b.uniq i.hn (un x') h'.b
    exact Subtype.ext (Prod.ext (RingHom.ext fun b => end_ext h.b.bc ((h.ι b).trans (h'.ι b).symm))
      (funext fun j => Subtype.ext (pt_ext h.b.bc ((h.Q j).trans (h'.Q j).symm))))
  let xu : ∀ {T : Type} [CommRing T], (R →+* T) → NaiveModuliObject₃ i T → (Sp T ⟶ M) := fun s u =>
    (pt _ (spm s) ⟨u.u, u.theta⟩).1
  have h3 : ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₃ i T), ∃ (a : F.obj (xu s u)) (g : _),
      IsNaiveBaseChangeMorphism (RingHom.id T) u (toN a) g := fun s u => by
    obtain ⟨g, hg⟩ := h1 (RingHom.id _) (spm s) ⟨u.u, u.theta⟩ (x' := xu s u) (by rw [specMap_ringHom_id₆]; simp [xu])
    exact ⟨⟨((bcE bh hg.bc).comp u.ι, fun j => ⟨bcP hg.bc (u.Q j), torsion_nsmul_pointBaseChange_eq_zero _ (u.Q_tors j)⟩),
      cond_baseChange bh hg.bc hg.li ⟨(rosati_iff_isRosatiFamily _ u.u.pol_isInvertible).1 u.ros, (nrm_iff _ _ u.u.pol_isInvertible).1 u.nrm⟩⟩,
      g, hg, fun b => endBaseChange_comp bh hg.bc _, fun j => pointBaseChange_comp hg.bc _⟩
  choose str gs hs using @h3
  have key : ∀ {T T' : Type} [CommRing T] [CommRing T'] (s : R →+* T) (s' : R →+* T') (φ : T →+* T') (u : NaiveModuliObject₃ i T)
      (u' : NaiveModuliObject₃ i T') (g), IsNaiveBaseChangeMorphism φ u u' g → spm φ ≫ xu s u = xu s' u' → r.pt (str s' u') = spm φ ≫ r.pt (str s u) := by
    intro T T' _ _ s s' φ u u' g h e
    rw [← r.nat φ e, nb_uniq (h.comp (hs s' u') (RingHom.id_comp _))
      ((hs s u).comp (nb_map φ e _) (RingHom.comp_id _))]
  have : QuasiCompact (qι ≫ ProjSpace.π R qn) := eq ▸ hqc
  refine ⟨⟨Z, ζ ≫ π, ⟨qn, M, ζ, qι, hζ, hq, QuasiCompact.of_comp qι (ProjSpace.π R qn), by rw [eq]⟩,
    fun s u => r.pt (str s u), fun s u => ?_, fun {T _} s z hz => ?_, fun {T _} s u u' => ⟨fun h => ?_, fun h => ?_⟩,
    fun {T T' _ _} s φ u u' g h => ?_⟩⟩
  · rw [← Category.assoc, r.ovr]; exact (pt _ _ _).2
  · obtain ⟨a, ha⟩ := r.surj z rfl
    have e : spm (RingHom.id T) ≫ z ≫ ζ = xu s (toN a) := by
      rw [specMap_ringHom_id₆, Category.id_comp]
      refine (hw (z ≫ ζ)).symm.trans ?_
      have cg : ∀ s s' v, s = s' → (pt T s v).1 = (pt T s' v).1 := by rintro _ _ _ rfl; rfl
      exact cg _ _ _ (by rw [Category.assoc, hz])
    refine ⟨toN a, ?_⟩
    change r.pt _ = z
    rw [nb_uniq (hs s (toN a)) (nb_map _ e a), r.nat, ha, specMap_ringHom_id₆, Category.id_comp]
  · have e : spm (RingHom.id T) ≫ xu s u = xu s u' := by
      rw [specMap_ringHom_id₆, Category.id_comp, ← r.ovr (str s u), ← r.ovr (str s u')]; exact congrArg (· ≫ ζ) h
    have e1 : F.map _ e (str s u) = str s u' := r.inj _ _ (by rw [r.nat, specMap_ringHom_id₆, Category.id_comp]; exact h)
    obtain ⟨b, hb⟩ := ((hs s u).comp (nb_map _ e _) (RingHom.comp_id _)).symm
    rw [e1] at *
    exact IsNaiveBaseChangeMorphism.iso_iff.2 ⟨_, (hs s u').comp hb (RingHom.comp_id _)⟩
  · obtain ⟨θ, hθ⟩ := IsNaiveBaseChangeMorphism.iso_iff.1 h
    have := key s s _ u' u θ hθ (by
      rw [specMap_ringHom_id₆, Category.id_comp]
      exact (congrArg Subtype.val (hM.pt_iso T (spm s) ⟨u.u, u.theta⟩ ⟨u'.u, u'.theta⟩ (iso_u h))).symm)
    rwa [specMap_ringHom_id₆, Category.id_comp] at this
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact key s _ φ u u' g ⟨⟨h1, PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h3, h4⟩, h2, h5⟩ (hM.pt_pullback T T' φ (spm s) (spm (φ.comp s))
      (specMap_ringHom_comp₂ _ _).symm ⟨u.u, u.theta⟩ ⟨u'.u, u'.theta⟩ ⟨g, h1.pb, h1.add, h4, h3⟩).symm
end Md
theorem moduli_existence_of_baseChange (bh : HomBaseChange) (io : IsogOf) : ModEx := by
  intro k _ _ D i R _ hn ht
  let c : ℤ := i.n * i.t
  have hu : IsUnit ((i.n : Localization.Away c) * i.t) := by
    simpa [c] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
  obtain ⟨M⟩ := @Md.nonempty_mod_of_finiteType _ _ _ _ i bh io (Localization.Away c) _ (Md.ft _ _
    (@Algebra.FiniteType.of_finitePresentation _ _ _ _ _
      (IsLocalization.Away.finitePresentation c (S := Localization.Away c))))
    (isUnit_of_mul_isUnit_left hu) (isUnit_of_mul_isUnit_right hu)
  exact Md.nonempty_mod_baseChange (IsLocalization.Away.lift c (g := Int.castRingHom R) (by simpa [c] using hn.mul ht)) M
end SG

end
end
end MiddleDegreeVanishing
