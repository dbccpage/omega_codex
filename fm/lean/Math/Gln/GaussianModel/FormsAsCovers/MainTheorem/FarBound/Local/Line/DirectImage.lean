import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.FreeResolution

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational FormsAsCovers.Language Transport Grand Grand.GradedComplexes FormsAsCovers.Rate.Fast CochainComplex
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh)
open Tests.Mods (Avoids)
open RamanujanBound.Descent (cone coneCongr)

variable {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  {R : Type} [Ring R] (f : AxesMap 𝔸' 𝔸) {K L : GradedComplex 𝒜 R} {a b g : G'}

theorem saturated_res (s : ∀ a, 𝔸.Saturated K a) (a) : 𝔸'.Saturated ((f.restrictComplex₂ R).obj K) a := by
  obtain ⟨L, u, i, l, l'⟩ := f.exists_local K
  have iso a j : IsIso ((PartCohomology 𝒜' R a j).map ((f.restrictComplex₂ R).map u)) := (saturated_iff_of_isoMod i (l _)).1 (s _) j
  generalize (f.restrictComplex₂ R).map u = v at iso
  refine (saturated_iff_of_isoMod (u := v) (fun j => ?_) (l' a)).2 (iso a)
  have : IsIso (HomologicalComplex.homologyMap v j) := (GrMod.isIso_iff _).2 fun a => (NatIso.isIso_map_iff (Serre.homologyIso (GrMod.eval 𝒜' _ a) j) v).1 (iso a j)
  exact ObjectProperty.isoModSerre_of_isIso ..

variable (R) in
def resTwist (g : G') : GrMod.twistF 𝒜 _ (f.deg g) ⋙ f.res R ≅ f.res R ⋙ GrMod.twistF 𝒜' _ g :=
  NatIso.ofComponents (fun M => Hom.isoMk' (fun c => castIso M (f.deg.map_add c g).symm) fun c d x m =>
    Hom.cast_comm M (f.deg.map_add c g).symm (f.deg.map_add d g).symm ((M.twist (f.deg g)).restrict_act _ _ f.mem m)
      (M.restrict_act (a := c + g) (b := d + g) _ _ f.mem (by simpa)) rfl) fun u => GrMod.hom_ext fun _ => (u.comm ..).symm

abbrev KeepsCentre : Prop := ∀ ⦃g⦄ (x : Subring.center B'), x.1 ∈ 𝒜' g → f.ring x ∈ Subring.center B

variable {f} in
@[reducible] def KeepsCentre.deg (c : KeepsCentre f) : GenericFibreTheory.Rational.Deg 𝒜' ⥤ GenericFibreTheory.Rational.Deg 𝒜 where
  obj a := ⟨f.deg a.g⟩
  map {a b} x := ⟨⟨_, c x.1 x.2⟩, show f.ring x.1 ∈ 𝒜 (f.deg b.g - f.deg a.g) from f.deg.map_sub .. ▸ f.mem _ _ x.2⟩
  map_id _ := Subtype.ext (Subtype.ext f.ring.map_one)
  map_comp _ _ := Subtype.ext (Subtype.ext (f.ring.map_mul ..))

instance (c : KeepsCentre f) : c.deg.Additive := ⟨Subtype.ext (Subtype.ext (f.ring.map_add ..))⟩

variable {f} in
def KeepsCentre.onComplex (c : KeepsCentre f) (K : GradedComplex 𝒜 R) : c.deg.mapMat_ ⋙ onComplex K ⋙ f.restrictComplex₂ R ≅ onComplex ((f.restrictComplex₂ R).obj K) :=
  let swap (g : G') : (f.restrictComplex₂ R).obj ((twistComplex 𝒜 R (f.deg g)).obj K) ≅ (twistComplex 𝒜' R g).obj ((f.restrictComplex₂ R).obj K) := (NatIso.mapHomologicalComplex (resTwist R f g) _).app K
  have := Abelian.hasFiniteBiproducts (C := GradedComplex 𝒜' R)
  have : c.deg.mapMat_.Additive := ⟨funext₂ fun _ _ => c.deg.map_add⟩
  matExt <| NatIso.ofComponents (fun a => (f.restrictComplex₂ R).mapIso (onComplexIso K (c.deg.obj a)) ≪≫ swap a.g ≪≫ (onComplexIso _ a).symm) fun {a b} x => by
    have : (f.restrictComplex₂ R).map (((twistMultiplication 𝒜 _ (c.deg.map x).1 (f.deg a.g) (f.deg b.g)).mapHomologicalComplex _).app K) ≫ (swap b.g).hom =
        (swap a.g).hom ≫ ((twistMultiplication 𝒜' _ x.1 a.g b.g).mapHomologicalComplex _).app ((f.restrictComplex₂ R).obj K) :=
      HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun g => Hom.cast_comm (K.X n) (f.deg.map_add g a.g).symm (f.deg.map_add g b.g).symm rfl
        ((K.X n).restrict_act (a := g + a.g) (b := g + b.g) (x := x.1.1) _ _ f.mem (by rw [add_sub_add_left_eq_sub]; exact x.2)) rfl
    change (f.restrictComplex₂ R).map ((GenericFibreTheory.Rational.onComplex K).map ((Mat_.embedding _).map (c.deg.map x))) ≫ _ = _
    simp only [Iso.trans_hom, Functor.comp_map, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, onComplexIso_comm, Functor.map_comp_assoc, reassoc_of% this]
    congr 2
    rw [Iso.eq_inv_comp, ← onComplexIso_comm_assoc, Iso.hom_inv_id, Category.comp_id]

variable [BigLength R] {X Y Z : 𝔸.Mod R}

theorem isIso_res (s : ∀ a, 𝔸.Saturated K a) (t : ∀ a, 𝔸.Saturated L a) (u : K ⟶ L) (i : IsIso ((𝔸.Q R).map u)) : IsIso ((𝔸'.Q R).map ((f.restrictComplex₂ R).map u)) :=
  (isIso_iff_of_saturated (saturated_res f s) (saturated_res f t) _).2 fun a j =>
    (objectLength_congr ((PartCohomology 𝒜' R a j).mapIso (mappingCone.mapHomologicalComplexIso u (f.res R)))).symm.trans ((isIso_iff_of_saturated s t u).1 i (f.deg a) j)

variable (𝔸 R) in
def cechIso : 𝔸.Q R ≅ 𝔸.cech R ⋙ 𝔸.Q R :=
  NatIso.ofComponents (fun K => asIso ((𝔸.Q R).map ((𝔸.toCech R).app K))) fun u => (Functor.whiskerRight (𝔸.toCech R) (𝔸.Q R)).naturality u

variable (R) in
theorem exists_direct : ∃ F : 𝔸.Large R ⥤ 𝔸'.Large R, ∃ η : f.restrictComplex₂ R ⋙ 𝔸'.Q R ⟶ 𝔸.Q R ⋙ F, ∀ K, (∀ a, 𝔸.Saturated K a) → IsIso (η.app K) :=
  have e := Localization.fac (W := weak 𝔸 R) (𝔸.cech R ⋙ f.restrictComplex₂ R ⋙ 𝔸'.Q R)
    (fun K L u i => isIso_res f (𝔸.saturated_cech K) (𝔸.saturated_cech L) _ ((NatIso.isIso_map_iff (cechIso 𝔸 R) u).1 i)) (𝔸.Q R)
  ⟨_, Functor.whiskerRight (𝔸.toCech R) (f.restrictComplex₂ R ⋙ 𝔸'.Q R) ≫ e.inv, fun K s =>
    IsIso.comp_isIso' (isIso_res f s (𝔸.saturated_cech K) ((𝔸.toCech R).app K) inferInstance) (e.app K).isIso_inv⟩

theorem exists_direct_obj (X : 𝔸.Mod R) : ∃ Y : 𝔸'.Mod R, ∀ ⦃K⦄, Models 𝔸 K X → Models 𝔸' ((f.restrictComplex₂ R).obj K) Y := by
  obtain ⟨⟨F, η, i⟩, K, m⟩ := And.intro (exists_direct R f) (exists_models X)
  have e {K} (m : Models 𝔸 K X) := have := i K m.2; F.mapIso m.1.some ≪≫ (asIso (η.app K)).symm
  refine ⟨⟨F.obj X.obj, isFin_of_homologyLength_lt_top fun n _ => lt_of_eq_of_lt (congrArg _ (funext fun j => ?_)) (Large.esum_cohomologyLength_lt_top X.2 (f.deg (n • 𝔸'.h)))⟩, fun _ m => ⟨⟨e m⟩, saturated_res f m.2⟩⟩
  exact (Large.cohomologyLength_congr₂ (e m) ..).trans ((homologyLength_of_saturated (saturated_res f m.2 _) j).trans
    (.trans (objectLength_congr ((GrMod.eval _ _ _).mapIso ((K.sc j).mapHomologyIso (f.res R)))) ((Large.cohomologyLength_congr₂ m.1.some ..).trans (homologyLength_of_saturated (m.2 _) j)).symm))

@[irreducible] def direct (X : 𝔸.Mod R) : 𝔸'.Mod R := (exists_direct_obj f X).choose

theorem models_direct (m : Models 𝔸 K X) : Models 𝔸' ((f.restrictComplex₂ R).obj K) (direct f X) := by unfold direct; exact (exists_direct_obj f X).choose_spec m

theorem direct_ext (t : IsExt X Y Z) : IsExt (direct f X) (direct f Y) (direct f Z) := by
  obtain ⟨u, v, t⟩ := FinPart.isExt_iff.1 t
  obtain ⟨T, s, ⟨e⟩⟩ := exists_splits t
  obtain ⟨c, -⟩ := (s.isTri.of_iso (g' := ((cechIso 𝔸 R).app _).inv ≫ (𝔸.Q R).map T.g) ((cechIso 𝔸 R).app _) ((cechIso 𝔸 R).app _) (.refl _)
    ((cechIso 𝔸 R).hom.naturality T.f)).cone_unique (𝔸.isTri_cone ((𝔸.cech R).map T.f))
  have sat := 𝔸.saturated_cech (R := R)
  exact FinPart.isExt_iff.2 ((𝔸'.isTri_cone ((f.restrictComplex₂ R).map ((𝔸.cech R).map T.f))).isExt.of_iso
    (models_direct f (X := X) ⟨⟨ShortComplex.π₁.mapIso e ≪≫ (cechIso 𝔸 R).app _⟩, sat _⟩).1.some.symm
    (models_direct f (X := Y) ⟨⟨ShortComplex.π₂.mapIso e ≪≫ (cechIso 𝔸 R).app _⟩, sat _⟩).1.some.symm
    ((models_direct f (X := Z) ⟨⟨ShortComplex.π₃.mapIso e ≪≫ c⟩, fun a => saturated_mapping _ (sat _ a) (sat _ a)⟩).1.some ≪≫
      (𝔸'.Q R).mapIso (mappingCone.mapHomologicalComplexIso _ (f.res R))).symm)

theorem direct_iso (e : X ≅ Y) : Nonempty (direct f X ≅ direct f Y) :=
  let ⟨_, m⟩ := exists_models Y; ⟨ObjectProperty.isoMk _ ((models_direct f (X := X) ⟨⟨(isFin _).ι.mapIso e ≪≫ m.1.some⟩, m.2⟩).1.some ≪≫ (models_direct f m).1.some.symm)⟩

theorem direct_tw (g) (X : 𝔸.Mod R) : Nonempty (direct f ((tw 𝔸 R (f.deg g)).obj X) ≅ (tw 𝔸' R g).obj (direct f X)) :=
  let ⟨K, m⟩ := exists_models X
  ⟨ObjectProperty.isoMk _ ((models_direct f (m.tw _)).1.some ≪≫ (𝔸'.Q R).mapIso ((NatIso.mapHomologicalComplex (resTwist R f g) _).app K) ≪≫ ((models_direct f m).tw g).1.some.symm)⟩

theorem coh_direct (j) (X : 𝔸.Mod R) : Nonempty (coh j (direct f X) ≅ (coh j X).restrict f.deg f.ring f.mem) := by
  obtain ⟨K, m⟩ := exists_models X
  obtain ⟨⟨u, ⟨e⟩⟩, v, ⟨e'⟩⟩ := And.intro (m.rows j) ((models_direct f m).rows j)
  refine ⟨e' ≪≫ toSpaces.mapIso (Y := ⟨(f.res R).obj (K.homology j), fun _ => u _⟩) (ObjectProperty.isoMk _ ((K.sc j).mapHomologyIso (f.res R))) ≪≫
    Hom.isoMk' (fun _ => .refl _) (fun a b x m => ?_) ≪≫ (GrMod.restrictF _ f.deg f.ring f.mem).mapIso e.symm⟩
  exact (Category.comp_id _).trans (.trans (ObjectProperty.hom_ext _ (congrArg (toQuot R).map ((K.homology j).restrict_act _ _ f.mem m)))
    ((Category.id_comp _).trans ((toSpaces.obj ⟨_, u⟩).restrict_act _ _ f.mem m)).symm)

theorem rank_direct {x} (m : x ∈ 𝒜' (b - a)) (j) (X : 𝔸.Mod R) : rank ((coh j (direct f X)).act a b x) = rank ((coh j X).act (f.deg a) (f.deg b) (f.ring x)) :=
  let ⟨e⟩ := coh_direct f j X
  (rank_congr ((GrMod.eval _ _ a).mapIso e) ((GrMod.eval _ _ b).mapIso e) (e.hom.comm ..).symm).trans (congrArg _ ((coh j X).restrict_act _ _ f.mem m))

theorem len_direct (j a) (X : 𝔸.Mod R) : len ((coh j (direct f X)).obj a) = len ((coh j X).obj (f.deg a)) := len_congr ((GrMod.eval _ _ a).mapIso (coh_direct f j X).some)

theorem row_direct (a) (X : 𝔸.Mod R) : Tests.Mods.row (direct f X) a = Tests.Mods.row X (f.deg a) :=
  (hasSum_row _ a).unique (by simpa only [len_direct] using hasSum_row X _)

theorem chi_direct (a) (X : 𝔸.Mod R) : (direct f X).obj.chi a = X.obj.chi (f.deg a) :=
  let ⟨_, u, v⟩ := ((Frame.chi_eq_sum (direct f X) a).and (Frame.chi_eq_sum X (f.deg a))).exists; by simp only [u, v, len_direct]

theorem lossAt_direct {x} (m : x ∈ 𝒜' (b - a)) (X : 𝔸.Mod R) : lossAt a b x (direct f X) = lossAt (f.deg a) (f.deg b) (f.ring x) X :=
  (hasSum_lossAt a b x _).unique (by simpa only [isoError_eq, len_direct, rank_direct f m] using hasSum_lossAt _ _ _ X)

namespace KeepsCentre
variable {f} (c : KeepsCentre f)

def up (V : Ordinary 𝒜') : Ordinary 𝒜 := V.map c.deg.mapMat_.mapArrow.obj

theorem direct_apply (V : Ordinary 𝒜') {Y} (e : direct f X ≅ Y) : Nonempty (direct f ((c.up V).apply X) ≅ V.apply Y) := by
  induction V generalizing X Y with
  | nil => exact ⟨e⟩
  | cons x V h =>
    obtain ⟨K, m⟩ := exists_models X
    refine h (ObjectProperty.isoMk _ ((models_direct f ⟨⟨coneModel (c.deg.mapMat_.map x.hom) m.1.some⟩, fun a =>
      saturated_mapping _ (saturated_on m.2 _ a) (saturated_on m.2 _ a)⟩).1.some ≪≫ (𝔸'.Q R).mapIso (mappingCone.mapHomologicalComplexIso _ (f.res R)) ≪≫ ?_ ≪≫
        (coneModel x.hom ((isFin _).ι.mapIso e.symm ≪≫ (models_direct f m).1.some)).symm))
    let i := Functor.isoWhiskerRight (c.onComplex K) (𝔸'.Q R)
    exact (𝔸'.isTri_cone _).coneIso.symm ≪≫ (coneCongr (i.app x.left) (i.app x.right) (i.hom.naturality x.hom)).symm ≪≫ (𝔸'.isTri_cone _).coneIso

@[simps] def form (y : Form 𝒜') : Form 𝒜 := ⟨f.deg y.g, f.ring y.x, f.mem _ _ y.mem, fun z => (Subring.mem_center_iff.1 (c y.cen y.mem) z).symm⟩

theorem avoids {y} (u : Avoids (c.form y) X.obj) : Avoids y (direct f X).obj :=
  have : IsIso (sec y.cen y.g (direct f X)) := Robustness.Ranks.isIso_sec.2 fun a => by
    rw [lossAt_direct f (by simpa using y.mem), map_add]; exact (Robustness.Ranks.isIso_sec (y := (c.form y).cen)).1 u.iso.isIso_hom _
  (isFin _).ι.map_isIso (sec y.cen y.g (direct f X))

theorem kills {y} (k : Kills (c.form y) (𝟙 X.obj)) : Kills y (𝟙 (direct f X).obj) := by
  obtain ⟨⟨F, η, i⟩, K, m⟩ := And.intro (exists_direct R f) (exists_models X)
  have u := Strict.toTwist (x := (c.form y).cen) (a := f.deg y.g) m.1.some
  have v := Strict.toTwist (x := y.cen) (a := y.g) (models_direct f m).1.some
  have zero {w : K ⟶ (twistComplex 𝒜 R (f.deg y.g)).obj K} (z : (𝔸.Q R).map w = 0) : (𝔸'.Q R).map ((f.restrictComplex₂ R).map w) = 0 :=
    have := i _ (m.tw (f.deg y.g)).2
    ((cancel_mono (η.app _)).1 ((η.naturality w).trans (.trans (congrArg (_ ≫ F.map ·) (z.trans (Functor.map_zero ..).symm)) (η.naturality 0).symm))).trans (Functor.map_zero ..)
  replace u := zero_comp.symm.trans ((((Category.id_comp _).symm.trans k).symm =≫ _).trans u)
  refine (Category.id_comp _).trans (zero_of_comp_mono _ (v.trans (.trans (congrArg _ ?_) comp_zero)))
  refine .trans ?_ ((zero (zero_of_epi_comp _ u.symm) =≫ (𝔸'.Q R).map ((NatIso.mapHomologicalComplex (resTwist R f y.g) _).hom.app K)).trans zero_comp)
  refine .trans (congrArg _ (HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun g => ?_)) (Functor.map_comp ..)
  exact ((K.X n).restrict_act (a := g) (b := g + y.g) _ _ f.mem (by simpa using y.mem)).trans
    (((K.X n).act_comp (a := f.deg g) (b := f.deg g + f.deg y.g) (by simpa using f.mem _ _ y.mem) _ 1).trans (congrArg _ (one_mul _))).symm

theorem form_pow (y) (n : ℕ) : c.form (y ^ n) = c.form y ^ n := by
  have ext {u v : Form 𝒜} : u.g = v.g → u.x = v.x → u = v := by cases u; cases v; simp +contextual
  exact ext (f.deg.map_nsmul ..) (f.ring.map_pow ..)

end KeepsCentre
end FormsAsCovers.Summit.Far.Line
