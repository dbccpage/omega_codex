import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.LocalVanishing

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Axes Pairing Descent Serre Functor

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] HasDerivedCategory.standard

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r r' : ℕ} (𝔸' : Axes 𝒜' r') (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] [BigLength R]

def ofD : GrD 𝒜 R ⥤ 𝔸.Large R := Localization.lift (W := HomotopyCategory.quasiIso _ (.up ℤ)) (𝔸.LargeLocalisation R) (by
  rintro ⟨K⟩ ⟨L⟩ f h
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
  have : QuasiIso f := (HomotopyCategory.quotient_map_mem_quasiIso_iff f).1 h
  exact (inferInstance : IsIso ((𝔸.Q R).map f))) DerivedCategory.Qh

instance : Localization.Lifting DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ)) (𝔸.LargeLocalisation R) (ofD 𝔸 R) := Localization.liftingLift ..

def ofDIso : DerivedCategory.Qh ⋙ ofD 𝔸 R ≅ 𝔸.LargeLocalisation R := Localization.Lifting.iso _ (HomotopyCategory.quasiIso _ (.up ℤ)) _ _

instance : (ofD 𝔸 R).CommShift ℤ := commShiftOfLocalization DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ)) ℤ (𝔸.LargeLocalisation R) _

instance : NatTrans.CommShift (ofDIso 𝔸 R).hom ℤ := NatTrans.commShift_iso_hom_of_localization ..

instance : (ofD 𝔸 R).IsTriangulated := isTriangulated_of_precomp_iso (ofDIso 𝔸 R)

structure Fibred where
  deg : G' →+ G
  ring : B' →+* B
  mem (g) : ∀ x ∈ 𝒜' g, ring x ∈ 𝒜 (deg g)
  central : ∀ x ∈ Subring.center B', ring x ∈ Subring.center B
  divides (i) : ∃ a y, 𝔸.x i = ring (𝔸'.x a) * y

variable {𝔸' 𝔸 R}

theorem faint_mul {M : GrMod 𝒜 (ModuleCat.{0} R)} {x : Subring.center B} (h : faint 𝒜 R x.1 M) (y : B) : faint 𝒜 R (y * x) M :=
  Faint.of_mem (S := {x.1}) (n := 1) (by rintro _ rfl; exact center_commute x) (by rintro _ rfl; exact h)
    (by rw [pow_one]; exact Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_singleton x.1)))

def Commutes (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R)) (x : Subring.center B) (x' : Subring.center B') (g : G) (g' : G') : Prop :=
  ∃ e : GrMod.twistF 𝒜 _ g ⋙ T ≅ T ⋙ GrMod.twistF 𝒜' _ g', ∀ M, T.map ((toTwistF 𝒜 _ x g).app M) ≫ e.hom.app M = (toTwistF 𝒜' _ x' g').app (T.obj M)

theorem Commutes.large {T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R)} [T.Additive] {x x' g g'} (h : Commutes T x x' g g')
    {F : 𝔸.Large R ⥤ 𝔸'.Large R} (η : T.mapHomologicalComplex _ ⋙ 𝔸'.Q R ⟶ 𝔸.Q R ⋙ F) (iso : ∀ K, (∀ a, 𝔸.Saturated K a) → IsIso (η.app K)) (E) :
    Nonempty (F.obj ((𝔸.twist R g).obj E) ≅ (𝔸'.twist R g').obj (F.obj E)) ∧
      (IsIso ((𝔸.toTwist R x g).app E) → IsIso ((𝔸'.toTwist R x' g').app (F.obj E))) := by
  obtain ⟨e, h⟩ := h
  obtain ⟨K, sat, ⟨i⟩⟩ := Large.exists_saturated E
  have := iso K sat
  have := iso ((twistComplex 𝒜 R g).obj K) fun _ => saturated_twist.2 (sat _)
  let j := asIso (η.app K) ≪≫ F.mapIso i.symm
  let e' : (T.mapHomologicalComplex _).obj ((twistComplex 𝒜 R g).obj K) ≅ (twistComplex 𝒜' R g').obj ((T.mapHomologicalComplex _).obj K) :=
    (NatIso.mapHomologicalComplex e _).app K
  refine ⟨⟨F.mapIso ((Model.twist g).on i) ≪≫ (asIso (η.app ((twistComplex 𝒜 R g).obj K))).symm ≪≫ (𝔸'.Q R).mapIso e' ≪≫ ((Model.twist g').on j.symm).symm⟩, fun q => ?_⟩
  let f : K ⟶ (twistComplex 𝒜 R g).obj K := ((toTwistF 𝒜 _ x g).mapHomologicalComplex _).app K
  have : IsIso ((𝔸.Q R).map f) := (Form.isIso_toTwist_Q i.symm).1 q
  have : IsIso ((𝔸.Q R ⋙ F).map f) := F.map_isIso ((𝔸.Q R).map f)
  have : IsIso ((𝔸'.Q R).map ((T.mapHomologicalComplex _).map f)) := IsIso.of_isIso_fac_right (η.naturality f)
  have w : (T.mapHomologicalComplex _).map f ≫ e'.hom = ((toTwistF 𝒜' _ x' g').mapHomologicalComplex _).app ((T.mapHomologicalComplex _).obj K) :=
    HomologicalComplex.hom_ext _ _ fun n => h (K.X n)
  refine (Form.isIso_toTwist_Q j).2 ((congrArg (fun u => IsIso ((𝔸'.Q R).map u)) w).mp ?_)
  rw [(𝔸'.Q R).map_comp]; infer_instance

theorem negligible_of_ray {M : GrMod 𝒜 (ModuleCat.{0} R)} (h : ∀ n : ℕ, IsZero (M.obj (n • 𝔸.h))) : 𝔸.negligible R M := fun i => by
  simpa using (faint_iff (𝔸 := 𝔸) (x := 1) (M := M) i).2 fun n => .of_ker (0 : _ →ₗ[R] PUnit) (by simp) fun m _ => by
    rw [(ModuleCat.subsingleton_of_isZero (h n)).elim m 0, map_zero]; exact zero_mem _

namespace Fibred

variable (φ : Fibred 𝔸' 𝔸)

def cen (x : Subring.center B') : Subring.center B := ⟨_, φ.central x x.2⟩

variable (R) in
abbrev res := GrMod.restrictF (ModuleCat.{0} R) φ.deg φ.ring φ.mem

variable (R) in
abbrev restrictComplex := (φ.res R).mapHomologicalComplex (.up ℤ)

theorem saturated (K : GradedComplex 𝒜 R) (a) : 𝔸'.Saturated ((φ.restrictComplex R).obj ((𝔸.cech R).obj K)) a := by
  refine 𝔸'.saturated_of_loc ((𝔸'.loc R).prop_of_iso ((φ.res R).mapDerivedCategoryFactors.app _)
    (𝔸.cech_induction ((𝔸'.loc R).inverseImage (φ.res R).mapDerivedCategory) (fun i K h => ?_) K)) a
  obtain ⟨j, y, e⟩ := φ.divides i
  refine (𝔸'.loc R).prop_of_iso ((φ.res R).mapDerivedCategoryFactors.app _).symm (𝔸'.loc_of_inverts (𝔸'.form j) (fun _ t => t j) fun n a b q => ?_)
  have bij := (inverts_iff (𝔸.mem i)).1 (h n)
  have c := Subring.mem_center_iff.1 (φ.central _ (𝔸'.cen j).2) y
  have : Inverts (φ.deg 𝔸'.h) (φ.ring (𝔸'.x j)) (K.X n) := (inverts_iff (φ.mem _ _ (𝔸'.mem j))).2
    ⟨fun s t w => bij.1 (by dsimp only at w c ⊢; rw [e, ← c, mul_smul, mul_smul, w]), fun t => let ⟨s, w⟩ := bij.2 t; ⟨y • s, by rw [← w]; simp only [e, mul_smul]⟩⟩
  exact (congrArg IsIso ((K.X n).restrict_act _ _ φ.mem (by simpa [← q] using 𝔸'.mem j))).mpr (this _ _ (by rw [← q, φ.deg.map_add]))

theorem cohomologyDim_resCx_cech (K : GradedComplex 𝒜 R) (a j) : ((𝔸'.Q R).obj ((φ.restrictComplex R).obj ((𝔸.cech R).obj K))).hl a j = ((𝔸.Q R).obj K).hl (φ.deg a) j :=
  (Large.cohomologyLength_of_saturated₂ (φ.saturated K a) j).trans ((Large.cohomologyLength_congr₂ (asIso ((𝔸.Q R).map ((𝔸.toCech R).app K))) _ _).trans (Large.cohomologyLength_of_saturated₂ (𝔸.saturated_cech K (φ.deg a)) j)).symm

variable (R) in
structure Image where
  F : 𝔸.Large R ⥤ 𝔸'.Large R
  [shift : F.CommShift ℤ]
  [tri : F.IsTriangulated]
  η : φ.restrictComplex R ⋙ 𝔸'.Q R ⟶ 𝔸.Q R ⋙ F
  iso (K) : (∀ a, 𝔸.Saturated K a) → IsIso (η.app K)

instance : Nonempty (φ.Image R) := by
  obtain ⟨T, _, _, ⟨e⟩⟩ : ∃ (T : GrD 𝒜 R ⥤ 𝔸'.Large R) (_ : T.CommShift ℤ) (_ : T.IsTriangulated), Nonempty (DerivedCategory.Q ⋙ T ≅ φ.restrictComplex R ⋙ 𝔸'.Q R) :=
    ⟨(φ.res R).mapDerivedCategory ⋙ ofD 𝔸' R, inferInstance, inferInstance, ⟨isoWhiskerRight (φ.res R).mapDerivedCategoryFactors (ofD 𝔸' R) ≪≫
      isoWhiskerLeft (φ.restrictComplex R) (isoWhiskerRight (DerivedCategory.quotientCompQhIso _).symm (ofD 𝔸' R) ≪≫ isoWhiskerLeft (HomotopyCategory.quotient _ _) (ofDIso 𝔸' R))⟩⟩
  obtain ⟨F, _, _, η, iso, cech⟩ : ∃ (F : GradedHomotopyCategory 𝒜 R ⥤ 𝔸'.Large R) (_ : F.CommShift ℤ) (_ : F.IsTriangulated) (η : φ.restrictComplex R ⋙ 𝔸'.Q R ⟶ HomotopyCategory.quotient _ _ ⋙ F),
      (∀ K, (∀ a, 𝔸.Saturated K a) → IsIso (η.app K)) ∧ ∀ K, IsIso ((HomotopyCategory.quotient _ _ ⋙ F).map ((𝔸.toCech R).app K)) := by
    let i := isoWhiskerRight (DerivedCategory.quotientCompQhIso _) ((𝔸.sat R).F ⋙ T)
    have key {X Y} {f : X ⟶ Y} (w : (derived (𝔸.torsion R)).trW f) (a : 𝔸.loc R X) (b : 𝔸.loc R Y) : IsIso f :=
      ((𝔸.loc R).isLocal_iff_isIso f a b).1 (𝔸.isLocal_of_trW w)
    refine ⟨DerivedCategory.Qh ⋙ (𝔸.sat R).F ⋙ T, inferInstance, inferInstance, e.inv ≫ whiskerLeft DerivedCategory.Q (whiskerRight (𝔸.sat R).η T) ≫ i.inv,
      fun K h => ?_, fun K => (NatIso.isIso_map_iff i _).2 ?_⟩
    · have := key ((𝔸.sat R).trW _) (loc_of_saturated h) ((𝔸.sat R).loc _)
      exact IsIso.comp_isIso' (e.app K).isIso_inv (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ T _ this) (i.app K).isIso_inv)
    · refine @Functor.map_isIso _ _ _ _ _ _ T _ (((𝔸.loc R).isLocal_iff_isIso _ ((𝔸.sat R).loc _) ((𝔸.sat R).loc _)).1 ?_)
      refine (𝔸.loc R).isLocal.of_precomp (W' := (𝔸.loc R).isLocal) _ _ (𝔸.isLocal_of_trW ((𝔸.sat R).trW _)) ?_
      exact (congrArg (fun f => (𝔸.loc R).isLocal f) ((𝔸.sat R).η.naturality _)).mp
        ((𝔸.loc R).isLocal.comp_mem _ _ (𝔸.isLocal_of_trW ((trW_Q _).2 (𝔸.isoMod_toCech K))) (𝔸.isLocal_of_trW ((𝔸.sat R).trW _)))
  have zero (K : GradedHomotopyCategory 𝒜 R) (z : 𝔸.null R K) : IsZero (F.obj K) := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    have := iso _ (𝔸.saturated_cech K)
    refine .of_iso ?_ (asIso ((HomotopyCategory.quotient _ _ ⋙ F).map ((𝔸.toCech R).app K)) ≪≫ (asIso (η.app ((𝔸.cech R).obj K))).symm)
    exact Large.isZero_iff.2 fun a j => (φ.cohomologyDim_resCx_cech _ a j).trans (Large.isZero_iff.1 (isZero_Qh_iff.2 z) _ _)
  have inv : (𝔸.null R).trW.IsInvertedBy F := fun _ _ _ ⟨_, _, w, t, z⟩ => (IsTri.map ⟨w, t⟩ F).isIso_left.2 (zero _ z)
  let := commShiftOfLocalization (𝔸.LargeLocalisation R) (𝔸.null R).trW ℤ F (Localization.lift F inv (𝔸.LargeLocalisation R))
  let i := Localization.Lifting.iso (𝔸.LargeLocalisation R) (𝔸.null R).trW F (Localization.lift F inv (𝔸.LargeLocalisation R))
  have : NatTrans.CommShift i.hom ℤ := NatTrans.commShift_iso_hom_of_localization ..
  have := isTriangulated_of_precomp_iso i
  exact ⟨⟨Localization.lift F inv (𝔸.LargeLocalisation R), η ≫ whiskerLeft _ i.inv, fun K h => IsIso.comp_isIso' (iso K h) (i.app _).isIso_inv⟩⟩

variable (R) in
def image : 𝔸.Large R ⥤ 𝔸'.Large R := (Classical.arbitrary (φ.Image R)).F

instance : (φ.image R).CommShift ℤ := (Classical.arbitrary (φ.Image R)).shift

instance : (φ.image R).IsTriangulated := (Classical.arbitrary (φ.Image R)).tri

variable (R) in
def toImage : φ.restrictComplex R ⋙ 𝔸'.Q R ⟶ 𝔸.Q R ⋙ φ.image R := (Classical.arbitrary (φ.Image R)).η

theorem isIso_toImage (K) (h : ∀ a, 𝔸.Saturated K a) : IsIso ((φ.toImage R).app K) := (Classical.arbitrary (φ.Image R)).iso K h

instance (K) : IsIso ((φ.toImage R).app ((𝔸.cech R).obj K)) := φ.isIso_toImage _ (𝔸.saturated_cech K)

def imageIso (K : GradedComplex 𝒜 R) : (φ.image R).obj ((𝔸.Q R).obj K) ≅ (𝔸'.Q R).obj ((φ.restrictComplex R).obj ((𝔸.cech R).obj K)) :=
  (φ.image R).mapIso (asIso ((𝔸.Q R).map ((𝔸.toCech R).app K))) ≪≫ (asIso ((φ.toImage R).app ((𝔸.cech R).obj K))).symm

theorem cohomologyDim_directImage (E : 𝔸.Large R) (a j) : ((φ.image R).obj E).hl a j = E.hl (φ.deg a) j := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  exact (Large.cohomologyLength_congr₂ (φ.imageIso K) a j).trans (φ.cohomologyDim_resCx_cech K a j)

theorem exists_esize_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R), esize ((φ.image R).obj E) ≤ C * esize E :=
  (Controlled.sum (.range (r' + 1)) fun n => 𝔸.controlled (φ.deg (n • 𝔸'.h))).esum_le_mul_esize.imp fun C h R _ _ E => by
    rw [Large.esize_eq_esum_first]; unfold Large.first; simpa only [cohomologyDim_directImage] using h R E

theorem commutes {g : G'} {x : Subring.center B'} (m : x.1 ∈ 𝒜' g) : Commutes (φ.res R) (φ.cen x) x (φ.deg g) g :=
  have e c : φ.deg c + φ.deg g = φ.deg (c + g) := (φ.deg.map_add ..).symm
  ⟨NatIso.ofComponents (fun M => Hom.isoMk' (fun c => castIso M (e c)) fun c d _ m => Hom.cast_comm M (e c) (e d)
    ((M.twist (φ.deg g)).restrict_act _ _ φ.mem m) (M.restrict_act _ _ φ.mem (by simpa)) rfl) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm,
    fun M => GrMod.hom_ext fun a => (act_comp_one M (e a) _).trans (M.restrict_act _ _ φ.mem (by simpa)).symm⟩

theorem image_twist {g : G'} {x : Subring.center B'} (m : x.1 ∈ 𝒜' g) (E : 𝔸.Large R) :
    Nonempty ((φ.image R).obj ((𝔸.twist R (φ.deg g)).obj E) ≅ (𝔸'.twist R g).obj ((φ.image R).obj E)) ∧
      (IsIso ((𝔸.toTwist R (φ.cen x) (φ.deg g)).app E) → IsIso ((𝔸'.toTwist R x g).app ((φ.image R).obj E))) :=
  (φ.commutes m).large (φ.toImage R) φ.isIso_toImage E

theorem faint_res {g : G'} {x : Subring.center B'} (m : x.1 ∈ 𝒜' g) (M) (h : faint 𝒜 R (φ.ring x) M) : faint 𝒜' R x.1 ((φ.res R).obj M) := by
  refine (Form.of x m).faint_iff.2 fun a => .trans ?_ ((Form.of (φ.cen x) (φ.mem _ _ m)).faint_iff.1 h (φ.deg a))
  refine congrArg (fun S : Submodule R (M.obj (φ.deg a)) => moduleLength R (_ ⧸ S)) (iSup_congr fun n => ?_)
  refine (congrArg (·.hom.ker) (M.restrict_act _ _ φ.mem (a := a) (b := n • g + a) (x := x.1 ^ n) (by simpa using SetLike.pow_mem_graded n m))).trans ?_
  change (M.act _ (φ.deg (n • g + a)) (φ.ring (x.1 ^ n))).hom.ker = (M.act _ (n • φ.deg g + φ.deg a) (φ.ring x ^ n)).hom.ker
  rw [φ.deg.map_add, φ.deg.map_nsmul, φ.ring.map_pow]

theorem off_image {g : G'} {x : Subring.center B'} (m : x.1 ∈ 𝒜' g) {E : 𝔸.Large R} (h : Off (φ.cen x) E) : Off x ((φ.image R).obj E) := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  have : Within (faint 𝒜 R (φ.cen x).1) ((𝔸.cech R).obj K) := fun j => 𝔸.prop_cech _ (fun y M h => y.faint_away (faint_mul h _)) fun i n _ _ =>
    (𝔸.form i).faint_away ((center_commute (φ.cen x) (𝔸.x i)).eq ▸ h K (.refl _) i n)
  exact (off_Q fun i j => (center_commute x (𝔸'.x i)).eq ▸ faint_mul (this.map (φ.res R) (φ.faint_res m) j) _).of_iso (φ.imageIso K).symm

theorem isIso_of_saturated {K : GradedComplex 𝒜 R} (h : ∀ n : ℕ, 𝔸.Saturated K (φ.deg (n • 𝔸'.h))) : IsIso ((φ.toImage R).app K) := by
  let f : K ⟶ (𝔸.cech R).obj K := (𝔸.toCech R).app K
  have : IsIso ((𝔸.Q R ⋙ φ.image R).map f) := (φ.image R).map_isIso ((𝔸.Q R).map ((𝔸.toCech R).app K))
  suffices IsIso ((φ.restrictComplex R ⋙ 𝔸'.Q R).map f) from IsIso.of_isIso_fac_right ((φ.toImage R).naturality f).symm
  refine (isIso_Q_iff ((φ.restrictComplex R).map f)).2 fun j => ?_
  have (n : ℕ) : IsIso ((GrMod.eval 𝒜' _ (n • 𝔸'.h)).map (HomologicalComplex.homologyMap ((φ.restrictComplex R).map f) j)) :=
    (NatIso.isIso_map_iff (homologyIso (GrMod.eval 𝒜' _ (n • 𝔸'.h)) j) ((φ.restrictComplex R).map f)).1 ((h n).isIso_HP (𝔸.saturated_cech K _) ((𝔸.toCech R).app K) j)
  exact ⟨negligible_of_ray fun n => (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (GrMod.eval 𝒜' _ (n • 𝔸'.h)) _),
    negligible_of_ray fun n => (isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (GrMod.eval 𝒜' _ (n • 𝔸'.h)) _)⟩

variable (R) in
def ofImage : φ.res R ⋙ 𝔸'.of R ⟶ 𝔸.of R ⋙ φ.image R :=
  whiskerRight (HomologicalComplex.singleMapHomologicalComplex (φ.res R) (.up ℤ) 0).inv (𝔸'.Q R) ≫ whiskerLeft (HomologicalComplex.single _ _ 0) (φ.toImage R)

theorem isIso_of_good {M} (h : ∀ n : ℕ, 𝔸.Good M (φ.deg (n • 𝔸'.h))) : IsIso ((φ.ofImage R).app M) :=
  IsIso.comp_isIso' ((𝔸'.Q R).mapIso ((HomologicalComplex.singleMapHomologicalComplex (φ.res R) (.up ℤ) 0).app M)).isIso_inv (φ.isIso_of_saturated h)

end Fibred

end

end ArthurParameters.Tower
