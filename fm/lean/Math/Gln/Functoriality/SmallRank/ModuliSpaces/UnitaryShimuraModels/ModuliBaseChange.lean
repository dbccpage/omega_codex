import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.LevelRigidity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace UnitaryShimuraModels.Md
open AbS Cl
variable {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {g d n : ℕ}
abbrev SmallPolarisedAbelianScheme := PolarisedAbelianScheme.{0}
def pc (u : SmallPolarisedAbelianScheme g d n T) : Pic (ofPolarisedAbelianScheme u).A := cl u.pol u.pol_isInvertible
def pP (u : SmallPolarisedAbelianScheme g d n T) (j : Fin (2 * g)) : (ofPolarisedAbelianScheme u).Pt (𝟙 _) := u.P j
structure PolarisedLocalBaseChange (φ : T →+* T') (u : SmallPolarisedAbelianScheme g d n T) (u' : SmallPolarisedAbelianScheme g d n T') (gA : (ofPolarisedAbelianScheme u').A ⟶ (ofPolarisedAbelianScheme u).A) : Prop where
  bc : IsBC φ (ofPolarisedAbelianScheme u) (ofPolarisedAbelianScheme u') gA
  li : pbc gA (pc u) - pc u' ∈ Loc (ofPolarisedAbelianScheme u').f
  P : ∀ j, (pP u' j).1 ≫ gA = spm φ ≫ (pP u j).1
theorem isBaseChange_id_iff {X X' : AbS T g} {θ : X'.A ⟶ X.A} : IsBC (RingHom.id T) X X' θ ↔ IsIso θ ∧
    ∃ h : θ ≫ X.f = X'.f, IsHom X' X ⟨θ, h⟩ := by
  constructor
  · intro hb
    have hp := hb.pb
    rw [specMap_ringHom_id₆] at hp
    refine ⟨hp.isIso_fst_of_isIso, hp.w.trans (Category.comp_id _), fun t x y => Subtype.ext ?_⟩
    exact (hb.add t x y).trans (AbelianSchemeRigidity.mul_congr' X.L (by rw [specMap_ringHom_id₆, Category.comp_id]) _ _ _ _ rfl rfl)
  · rintro ⟨_, h, hh⟩
    refine ⟨by rw [specMap_ringHom_id₆]; exact IsPullback.of_horiz_isIso ⟨by rw [h, Category.comp_id]⟩, fun t x y => ?_⟩
    exact (congrArg Subtype.val (hh t x y)).trans
      (AbelianSchemeRigidity.mul_congr' X.L (by rw [specMap_ringHom_id₆, Category.comp_id]) _ _ _ _ rfl rfl)
namespace PolarisedLocalBaseChange
variable {φ : T →+* T'} {ψ : T' →+* T''} {u : SmallPolarisedAbelianScheme g d n T} {u' : SmallPolarisedAbelianScheme g d n T'} {u'' : SmallPolarisedAbelianScheme g d n T''}
theorem refl (u : SmallPolarisedAbelianScheme g d n T) : PolarisedLocalBaseChange (RingHom.id T) u u (𝟙 _) :=
  ⟨isBaseChange_id_iff.2 ⟨IsIso.id _, Category.id_comp _, (Hom.id (ofPolarisedAbelianScheme u)).2⟩, by rw [picPullback_id, sub_self]; exact zero_mem _,
    fun j => by rw [specMap_ringHom_id₆]; simp⟩
theorem comp {a : (ofPolarisedAbelianScheme u').A ⟶ (ofPolarisedAbelianScheme u).A} {b : (ofPolarisedAbelianScheme u'').A ⟶ (ofPolarisedAbelianScheme u').A} (h : PolarisedLocalBaseChange φ u u' a) (h' : PolarisedLocalBaseChange ψ u' u'' b) {χ : T →+* T''}
    (e : ψ.comp φ = χ) : PolarisedLocalBaseChange χ u u'' (b ≫ a) := by
  subst e
  refine ⟨AbelianSchemeRigidity.IsBC.comp' h.bc h'.bc, ?_, fun j => by
    rw [← Category.assoc, h'.P, Category.assoc, h.P, specMap_ringHom_comp₂, Category.assoc]⟩
  have := add_mem (picPullback_mem_loc_of_mem_loc (ofPolarisedAbelianScheme u'').f b _ h'.bc.pb.w h.li) h'.li
  rwa [map_sub, picPullback_comp, sub_add_sub_cancel] at this
theorem cancel {a : (ofPolarisedAbelianScheme u').A ⟶ (ofPolarisedAbelianScheme u).A} {k : (ofPolarisedAbelianScheme u'').A ⟶ (ofPolarisedAbelianScheme u).A} {χ : T →+* T''} (h : PolarisedLocalBaseChange φ u u' a) (h' : PolarisedLocalBaseChange χ u u'' k)
    (e : ψ.comp φ = χ) : ∃ b, b ≫ a = k ∧ PolarisedLocalBaseChange ψ u' u'' b := by
  subst e
  have w : k ≫ (ofPolarisedAbelianScheme u).f = ((ofPolarisedAbelianScheme u'').f ≫ spm ψ) ≫ spm φ := by rw [Category.assoc, ← specMap_ringHom_comp₂]; exact h'.bc.pb.w
  have h1 := h.bc.pb.lift_fst _ _ w
  have h2 := h.bc.pb.lift_snd _ _ w
  refine ⟨_, h1, AbelianSchemeRigidity.IsBC.cancel _ h.bc h'.bc h1 h2, ?_, fun j => h.bc.pb.hom_ext ?_ ?_⟩
  · have := sub_mem h'.li (picPullback_mem_loc_of_mem_loc (ofPolarisedAbelianScheme u'').f _ _ h2 h.li)
    rwa [map_sub, picPullback_comp, h1, sub_sub_sub_cancel_left] at this
  · rw [Category.assoc, h1, h'.P, Category.assoc, h.P, specMap_ringHom_comp₂, Category.assoc]
  · rw [Category.assoc, h2, ← Category.assoc, (pP u'' j).2, Category.assoc]
    rw [(pP u' j).2]; simp
theorem uniq (hn : 3 ≤ n) (hu : IsUnit (n : T')) {a b : (ofPolarisedAbelianScheme u').A ⟶ (ofPolarisedAbelianScheme u).A} (h : PolarisedLocalBaseChange φ u u' a) (h' : PolarisedLocalBaseChange φ u u' b) :
    a = b := by
  obtain ⟨θ, e, hθ⟩ := h.cancel (ψ := RingHom.id _) h' (RingHom.id_comp _)
  obtain ⟨hi, w, hh⟩ := isBaseChange_id_iff.1 hθ.bc
  have : θ = 𝟙 _ := PolarisedAbelianScheme.iso_hom_eq_id_of_three_le hn hu u' (@asIso _ _ _ _ θ hi) w
    (fun t x y => congrArg Subtype.val (hh t x y)) (fun j => (hθ.P j).trans (by rw [specMap_ringHom_id₆]; simp [pP]))
    ((locIso_iff u'.f (invertible_pullback _ u'.pol_isInvertible) u'.pol_isInvertible).2 hθ.li)
  rw [← e, this, Category.id_comp]
theorem of_iso {u v : SmallPolarisedAbelianScheme g d n T} (h : u.Iso v) : ∃ θ, PolarisedLocalBaseChange (RingHom.id T) v u θ := by
  obtain ⟨e, he, h1, h2, h3⟩ := h
  exact ⟨e.hom, isBaseChange_id_iff.2 ⟨inferInstance, he, fun t x y => Subtype.ext (h1 t x y)⟩,
    (locIso_iff u.f (invertible_pullback _ v.pol_isInvertible) u.pol_isInvertible).1 h3, fun j => (h2 j).trans (by rw [specMap_ringHom_id₆]; exact (Category.id_comp _).symm)⟩
theorem picClass_sub_mem_of_pullback_iso {a : (ofPolarisedAbelianScheme u').A ⟶ (ofPolarisedAbelianScheme u).A} (h : Nonempty (pb a u.pol ≅ u'.pol)) :
    pbc a (pc u) - pc u' ∈ Loc (ofPolarisedAbelianScheme u').f :=
  (locIso_iff u'.f (invertible_pullback _ u.pol_isInvertible) u'.pol_isInvertible).1 (locIso_of_iso _ h)
theorem polarisedLocalBaseChange_of_isPullback (h : PolarisedAbelianScheme.IsPullback φ u u') : ∃ a, PolarisedLocalBaseChange φ u u' a := by
  obtain ⟨a, h0, h1, h2, h3⟩ := h
  exact ⟨a, ⟨h0, h1⟩, picClass_sub_mem_of_pullback_iso h3, h2⟩
end PolarisedLocalBaseChange
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
structure NaiveObjectLocalBaseChange (φ : T →+* T') (u : NaiveModuliObject₂ i T) (u' : NaiveModuliObject₂ i T') (gA : u'.X.A ⟶ u.X.A) : Prop where
  b : PolarisedLocalBaseChange φ u.u u'.u gA
  ι : ∀ b, em (u'.ι b) ≫ gA = gA ≫ em (u.ι b)
  Q : ∀ s, (u'.Q s).1 ≫ gA = spm φ ≫ (u.Q s).1
namespace NaiveObjectLocalBaseChange
variable {φ : T →+* T'} {ψ : T' →+* T''} {u : NaiveModuliObject₂ i T} {u' : NaiveModuliObject₂ i T'} {u'' : NaiveModuliObject₂ i T''}
theorem refl (u : NaiveModuliObject₂ i T) : NaiveObjectLocalBaseChange (RingHom.id T) u u (𝟙 _) :=
  ⟨PolarisedLocalBaseChange.refl _, fun _ => by simp, fun _ => by rw [specMap_ringHom_id₆]; simp⟩
theorem comp {a : u'.X.A ⟶ u.X.A} {b : u''.X.A ⟶ u'.X.A} (h : NaiveObjectLocalBaseChange φ u u' a) (h' : NaiveObjectLocalBaseChange ψ u' u'' b) {χ : T →+* T''}
    (e : ψ.comp φ = χ) : NaiveObjectLocalBaseChange χ u u'' (b ≫ a) :=
  ⟨h.b.comp h'.b e, fun c => by rw [← Category.assoc, h'.ι, Category.assoc, h.ι, Category.assoc],
    fun j => by rw [← e, ← Category.assoc, h'.Q, Category.assoc, h.Q, specMap_ringHom_comp₂, Category.assoc]⟩
theorem symm {u v : NaiveModuliObject₂ i T} {a : v.X.A ⟶ u.X.A} (h : NaiveObjectLocalBaseChange (RingHom.id T) u v a) :
    ∃ b, NaiveObjectLocalBaseChange (RingHom.id T) v u b := by
  obtain ⟨b, e, hb⟩ := h.b.cancel (ψ := RingHom.id _) (PolarisedLocalBaseChange.refl u.u) (RingHom.id_comp _)
  have := (isBaseChange_id_iff.1 h.b.bc).1
  refine ⟨b, hb, fun c => ?_, fun j => ?_⟩
  · rw [← cancel_mono a, Category.assoc, Category.assoc, h.ι, e, ← Category.assoc, e]; simp
  · rw [← cancel_mono a, Category.assoc, Category.assoc, h.Q, e, specMap_ringHom_id₆]; simp
theorem iso_iff {u v : NaiveModuliObject₂ i T} : u.Iso v ↔ ∃ θ, NaiveObjectLocalBaseChange (RingHom.id T) v u θ := by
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
end NaiveObjectLocalBaseChange
theorem iso_u {u v : NaiveModuliObject₂ i T} (h : u.Iso v) : u.u.Iso v.u := by
  obtain ⟨θ, h0, -, h2, h3, -⟩ := h
  exact ⟨@asIso _ _ _ _ (Hom.m θ) h0, Hom.over θ, fun t x y => congrArg Subtype.val (θ.2 t x y), h3, h2⟩
theorem nonempty_moduli_baseChange₂ {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : Mod i R) : Nonempty (Mod i R') := by
  obtain ⟨m, N, h, j, hh, hj, hq, e⟩ := M.qp
  let _ := ρ.toAlgebra
  let p := ProjSpace.map R R' m
  let π := pullback.snd h (pullback.fst j p) ≫ pullback.snd j p ≫ ProjSpace.π R' m
  have hp : IsPullback (pullback.fst h (pullback.fst j p)) π M.π (spm ρ) := by
    rw [← e]
    exact (IsPullback.of_hasPullback h _).paste_vert
      ((IsPullback.of_hasPullback j p).paste_vert (ProjSpace.isPullback_map R R' m))
  have w : ∀ {T : Type} [CommRing T] (s : R' →+* T) (u : NaiveModuliObject₂ i T), M.pt (s.comp ρ) u ≫ M.π = spm s ≫ spm ρ :=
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
end UnitaryShimuraModels.Md
