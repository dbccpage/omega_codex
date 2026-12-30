import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreSmoothBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianFactorThroughFlatSurjection
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace UnitaryAlgebraSetting
variable {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {X : AbS R g} {X' : AbS R' g}
  {gA : X'.A ⟶ X.A}
theorem pt_ext (h : IsBC φ X X' gA) {T : SmallScheme₄} {t' : T ⟶ Sp R'} {x y : X'.Pt t'}
    (e : x.1 ≫ gA = y.1 ≫ gA) : x = y :=
  Subtype.ext (h.pb.hom_ext e (x.2.trans y.2.symm))
def toB (h : IsBC φ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp R') : X'.Pt t' →+ X.Pt (t' ≫ spm φ) :=
  AddMonoidHom.mk' (fun x => ⟨x.1 ≫ gA, by rw [Category.assoc, h.pb.w, ← Category.assoc, x.2]⟩)
    fun x y => Subtype.ext (h.add t' x y)
@[simp] theorem toB_val (h : IsBC φ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp R') (x : X'.Pt t') :
    (toB h t' x).1 = x.1 ≫ gA := rfl
end UnitaryAlgebraSetting

theorem bcPt_holds : PointBaseChange := by
  intro R R' _ _ φ g X X' gA h T t'
  refine ⟨AddEquiv.ofBijective (UnitaryAlgebraSetting.toB h t') ⟨fun x y hxy => UnitaryAlgebraSetting.pt_ext h (congrArg Subtype.val hxy), ?_⟩,
    fun x => rfl⟩
  intro y
  exact ⟨⟨h.pb.lift y.1 t' y.2, h.pb.lift_snd _ _ _⟩, Subtype.ext (h.pb.lift_fst _ _ _)⟩

theorem bcEx_holds : AbelianSchemeBaseChangeExists := by
  intro R R' _ _ φ g X
  have hpb : IsPullback (pullback.fst X.f (spm φ)) (pullback.snd X.f (spm φ)) X.f (spm φ) :=
    IsPullback.of_hasPullback _ _
  have := X.bundle.smooth
  refine ⟨⟨pullback X.f (spm φ), pullback.snd X.f (spm φ), X.L.baseChange (spm φ), ?_,
    X.bundle.of_isPullback hpb, ?_⟩, pullback.fst _ _, ⟨hpb, ?_⟩⟩
  · intro T t x y
    simp only [RelativeGroupLaw.baseChange_mul]
    rw [X.comm]
  · exact topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected φ X.f
      X.bundle.connectedFibres g X.dim
  · intro T t' x y
    exact pullback.lift_fst _ _ _

theorem bcHom_holds : HomBaseChange := by
  intro R R' _ _ φ g g' X X' gX Y Y' gY hX hY
  have w : ∀ u : Hom X Y, (gX ≫ Hom.m u) ≫ Y.f = X'.f ≫ spm φ := fun u => by
    rw [Category.assoc, Hom.over, hX.pb.w]
  let bm : Hom X Y → (X'.A ⟶ Y'.A) := fun u => hY.pb.lift (gX ≫ Hom.m u) X'.f (w u)
  have bm_fst : ∀ u, bm u ≫ gY = gX ≫ Hom.m u := fun u => hY.pb.lift_fst _ _ _
  have bm_snd : ∀ u, bm u ≫ Y'.f = X'.f := fun u => hY.pb.lift_snd _ _ _
  have homOn_gal_bm : ∀ u, IsHom X' Y' ⟨bm u, bm_snd u⟩ := by
    intro u T t' x y
    have k : ∀ z : X'.Pt t', UnitaryAlgebraSetting.toB hY t' (Pt.res Y' z.1 z.2 ⟨bm u, bm_snd u⟩) =
        Hom.app u _ (UnitaryAlgebraSetting.toB hX t' z) := fun z => by
      apply Subtype.ext
      show (z.1 ≫ bm u) ≫ gY = (z.1 ≫ gX) ≫ Hom.m u
      rw [Category.assoc, bm_fst, Category.assoc]
    apply UnitaryAlgebraSetting.pt_ext hY
    show (UnitaryAlgebraSetting.toB hY t' _).1 = (UnitaryAlgebraSetting.toB hY t' _).1
    simp only [map_add, k]
  let b0 : Hom X Y → Hom X' Y' := fun u => ⟨⟨bm u, bm_snd u⟩, homOn_gal_bm u⟩
  have uniq : ∀ u (u' : Hom X' Y'), Hom.m u' ≫ gY = gX ≫ Hom.m u → u' = b0 u := fun u u' h =>
    Hom.ext' (hY.pb.hom_ext (h.trans (bm_fst u).symm) ((Hom.over u').trans (bm_snd u).symm))
  have kb : ∀ u, UnitaryAlgebraSetting.toB hY X'.f (b0 u).1 = Pt.res Y gX hX.pb.w u.1 := fun u => Subtype.ext (bm_fst u)
  refine ⟨AddMonoidHom.mk' b0 fun u v => (uniq _ _ ?_).symm, fun u => ⟨bm_fst u, uniq u⟩⟩
  show (UnitaryAlgebraSetting.toB hY X'.f ((b0 u).1 + (b0 v).1)).1 = (Pt.res Y gX hX.pb.w (u.1 + v.1)).1
  rw [map_add, map_add, kb, kb]
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace UnitaryAlgebraSetting
theorem pt_eq_of_affine {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T : SmallScheme₄} {t : T ⟶ Sp R}
    (P Q : X.Pt t)
    (h : ∀ (S : Type) [CommRing S] [Algebra R S] (u : Sp S ⟶ T) (hu : u ≫ t = spm (algebraMap R S)),
      Pt.res X u hu P = Pt.res X u hu Q) : P = Q := by
  apply Subtype.ext
  apply T.affineOpenCover.openCover.hom_ext
  intro i
  let S := T.affineOpenCover.X i
  let u : Spec S ⟶ T := T.affineOpenCover.f i
  let alg : Algebra R S := (Spec.preimage (u ≫ t)).hom.toAlgebra
  have hu : u ≫ t = spm (@algebraMap R S _ _ alg) := by
    show u ≫ t = Spec.map (CommRingCat.ofHom (Spec.preimage (u ≫ t)).hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact congrArg Subtype.val (@h S _ alg u hu)
end UnitaryAlgebraSetting

theorem factor_holds : Factor := by
  intro R _ g g' g'' X Y Z φ ψ hφ hker
  obtain ⟨hfin, hfl, hsurj⟩ := hφ
  have hkerT : ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (P : X.Pt t), Hom.app φ t P = 0 → Hom.app ψ t P = 0 := by
    intro T t P hP
    apply UnitaryAlgebraSetting.pt_eq_of_affine Z
    intro S _ _ u hu
    rw [← Hom.app_res, map_zero]
    apply hker S
    rw [Hom.app_res, hP, map_zero]
  obtain ⟨h, hh1, ⟨hh2, hhom⟩, huniq⟩ :=
    RelativeGroupLaw.existsUnique_comp_eq_of_forall_ker_of_flat_of_surjective X.L Y.L Z.L (Hom.m φ)
      (Hom.over φ) (fun t P Q => φ.2 t P Q) (Hom.m ψ) (Hom.over ψ) (fun t P Q => ψ.2 t P Q)
      (fun t P hP => hkerT t P hP)
  refine ⟨⟨⟨h, hh2⟩, fun t x y => hhom t x y⟩, Hom.ext' hh1, fun χ hχ => Hom.ext' (huniq _ ?_)⟩
  exact congrArg Hom.m hχ
end UnitaryShimuraModels
end
end
