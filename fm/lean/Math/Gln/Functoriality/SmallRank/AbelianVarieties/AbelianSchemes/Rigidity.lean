import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.TorsionRigidity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianNilpotentThickeningUniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SymmetricBirigidified
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.PicardH0PositiveOfTensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.H0InvariantUnderPicZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MumfordBundleDescentTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MumfordBundleDescentSymmetric
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslationIsoAlgClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialOfCharZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffMumfordSliceTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.IffMumfordBundleTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianDivisibilityOfAlgebraPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullTorsionPointsCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianMultipleAsComposition
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianHomSchemeHilbertPieces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionsRankTensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.FieldExtension
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS

theorem AbelianSchemeRigidity.rigid_nil {R R' : Type} [CommRing R] [IsNoetherianRing R] [CommRing R'] (φ : R →+* R')
    {g g' : ℕ} (X : AbS R g) (X' : AbS R' g) (gX : X'.A ⟶ X.A) (Y : AbS R g') (u : Hom X Y)
    (hb : IsBC φ X X' gX) (hs : Function.Surjective φ) (hn : IsNilpotent (RingHom.ker φ))
    (h : gX ≫ Hom.m u = gX ≫ Hom.m (0 : Hom X Y)) : u = 0 := by
  apply Hom.ext'
  refine RelativeGroupLaw.eq_of_forall_comp_eq_of_isNilpotent_ker_of_isNoetherianRing φ hs hn
    X.L Y.L X.bundle Y.bundle (Hom.m u) (Hom.m (0 : Hom X Y)) (Hom.over u) (Hom.over 0)
    (fun t P Q => Subtype.ext (congrArg Subtype.val (u.2 t P Q)))
    (fun t P Q => Subtype.ext (congrArg Subtype.val ((0 : Hom X Y).2 t P Q))) ?_
  intro T t P
  obtain ⟨l, hl, -⟩ := hb.pb.exists_lift P.1 t P.2
  rw [← hl, Category.assoc, Category.assoc, h]

theorem rigid_holds₂ : Rigid := by
  refine ⟨?_, AbelianSchemeRigidity.rigid_tor, ?_⟩
  · intro R R' _ _ _ φ g g' X X' gX Y u hb hφ h
    rcases hφ with ⟨hs, hn⟩ | hi
    · exact AbelianSchemeRigidity.rigid_nil φ X X' gX Y u hb hs hn h
    · exact AbelianSchemeRigidity.rigid_inj φ hi X X' gX Y u hb h
  · intro R R' _ _ _ φ g X Y X' Y' gX gY u u' hX hY hs hn hu hi
    exact AbelianSchemeRigidity.rigid_iso φ X Y X' Y' gX gY u u' hX hY hs hn hu hi

end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation
noncomputable section
namespace UnitaryShimuraModels.RosatiCalculusLemmas
open AbS
variable {R R' : Type} [CommRing R] [CommRing R'] {T T' : SmallScheme₄} {g : ℕ} {X : AbS R g}
def sq (X : AbS R g) : AbS R (g + g) where
  A := pullback X.f X.f
  f := prodStr X.f X.f
  L := X.L.prod X.L
  comm := RelativeGroupLaw.IsCommutative.prod X.comm X.comm
  bundle := X.bundle.prodStr_commRing X.bundle
  dim s := by
    have := X.bundle.smooth
    have := X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim
    have hs := smoothOfRelativeDimension_isStableUnderBaseChange.{0} g
    have : SmoothOfRelativeDimension g (pullback.fst X.f X.f) := MorphismProperty.pullback_fst _ _ ‹_›
    have : SmoothOfRelativeDimension (g + g) (prodStr X.f X.f) := inferInstance
    exact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ _ s
      ((X.bundle.prodStr_commRing X.bundle).connectedFibres s).nonempty
abbrev t0 (X : AbS R g) : pullback X.f X.f ⟶ Sp R := pullback.fst X.f X.f ≫ X.f
theorem w0 (t : T ⟶ Sp R) : t = t ≫ 𝟙 _ := (Category.comp_id _).symm
theorem tors [IsNoetherianRing R] (H : ClCalc) {B C : (pullback X.f X.f).Modules} (hB : Inv B) (hC : Inv C)
    (n : ℕ) (hn : 0 < n) (e : n • mk (t0 X) B hB = n • mk (t0 X) C hC)
    (e1 : mk (t0 X) (pb (pr (p1 X) 0) B) (hB.pullback _) = mk (t0 X) (pb (pr (p1 X) 0) C) (hC.pullback _))
    (e2 : mk (t0 X) (pb (pr 0 (p2 X)) B) (hB.pullback _) = mk (t0 X) (pb (pr 0 (p2 X)) C) (hC.pullback _)) :
    mk (t0 X) B hB = mk (t0 X) C hC := by
  obtain ⟨-, h2, -, h4, -⟩ := H R _ _ (sq X) (sq X)
  rw [← mk_tensorPower _ hB n (inv_tensorPower hB n), ← mk_tensorPower _ hC n (inv_tensorPower hC n), mk_eq] at e
  have sc := (h4 B C n hB hC hn).1 (h2 _ _ (inv_tensorPower hB n) (inv_tensorPower hC n) e)
  let u : (sq X).Pt (t0 X) := prodPairPt (p1 X) (0 : X.Pt (t0 X))
  let v : (sq X).Pt (t0 X) := prodPairPt (0 : X.Pt (t0 X)) (p2 X)
  have huv : u + v = identityPoint (sq X) := by
    refine (RelativeGroupLaw.prodPairPt_mul_prodPairPt X.L X.L _ _ _ _ _).trans ?_
    rw [show X.L.mul _ (p1 X) (0 : X.Pt (t0 X)) = p1 X from add_zero (p1 X),
      show X.L.mul _ (0 : X.Pt (t0 X)) (p2 X) = p2 X from zero_add (p2 X)]
    exact Subtype.ext (pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  have := same_pts (X := sq X) (t0 X) (w0 _) hB hC sc u v
  unfold Lam at this
  rw [huv, show ev (X := sq X) (t0 X) hB u = ev (X := sq X) (t0 X) hC u from e1,
    show ev (X := sq X) (t0 X) hB v = ev (X := sq X) (t0 X) hC v from e2, sub_left_inj, sub_left_inj] at this
  exact (mk_eq _ _).2 ((lIso_iff_ev_eq (X := sq X) hB hC).2 this)
variable {O : Type} [Ring O] [StarRing O] (i : O →+* End X)
variable (s : T ⟶ Sp R') {t : T ⟶ Sp R} {φ : Sp R' ⟶ Sp R} {M M' : X.A.Modules}
theorem mk_pullback_mumfordBundle_smul (h : Inv M) (a b : End X) (x y : X.Pt t) (h') :
    mk s (pb (pr x y) (pb (pr (a • p1 X) (b • p2 X)) (mumfordBundle X.f X.L M))) h' = Lam s h (a • x) (b • y) := by
  rw [mk_pullback_pullback s _ _ _ rfl _ _ ((inv_mumfordBundle h).pullback _)]
  refine mk_pullback_mumfordBundle_eq_lam s h _ _ _ ?_ ?_ _
  · rw [Category.assoc, prodPoint_fst, smul_val, smul_val, ← Category.assoc]; exact congrArg (· ≫ _) (prodPoint_fst x y)
  · rw [Category.assoc, prodPoint_snd, smul_val, smul_val, ← Category.assoc]; exact congrArg (· ≫ _) (prodPoint_snd x y)
theorem mk_pullback_mumfordBundle (h : Inv M) (x y : X.Pt t) :
    mk s (pb (pr x y) (mumfordBundle X.f X.L M)) ((inv_mumfordBundle h).pullback _) = Lam s h x y :=
  mk_pullback_mumfordBundle_eq_lam s h _ x y (prodPoint_fst x y) (prodPoint_snd x y) _
theorem rosati_iff_mumfordClass (h : Inv M) : Ros X i M ↔
    ∀ b, Lam (t0 X) h (p1 X) (i b • p2 X) = Lam (t0 X) h (i (star b) • p1 X) (p2 X) :=
  forall_congr' fun b => by rw [← mk_pullback_mumfordBundle, ← mk_pullback_mumfordBundle, mk_eq]; rfl
theorem Lam_smul_right_eq_Lam_star_smul_left (w : t = s ≫ φ) (h : Inv M) (e : Ros X i M) (b : O) (x y : X.Pt t) :
    Lam s h x (i b • y) = Lam s h (i (star b) • x) y := by
  have := (rosati_iff_mumfordClass i h).1 e b
  rw [← one_smul (End X) (p1 X), ← mul_smul, mul_one, ← one_smul (End X) (p2 X), ← mul_smul, mul_one,
    ← mk_pullback_mumfordBundle, ← mk_pullback_mumfordBundle] at this
  have := congrArg (pull s (pr x y) φ ((prodPoint_comp_structureMap x y).trans w)) this
  rw [pull_mk, pull_mk, mk_pullback_mumfordBundle_smul s h, mk_pullback_mumfordBundle_smul s h] at this
  simpa using this
theorem ros_of_ros_tp [IsNoetherianRing R] (H : ClCalc) (h : Inv M) (n : ℕ) (hn : 0 < n) (e : Ros X i (tp M n)) :
    Ros X i M := by
  refine (rosati_iff_mumfordClass i h).2 fun b => ?_
  have := (rosati_iff_mumfordClass i (inv_tensorPower h n)).1 e b
  rw [mumfordClass_tensorPower _ h, mumfordClass_tensorPower _ h] at this
  rw [← one_smul (End X) (p1 X), ← mul_smul, mul_one, ← one_smul (End X) (p2 X), ← mul_smul, mul_one,
    ← mk_pullback_mumfordBundle, ← mk_pullback_mumfordBundle] at this ⊢
  refine tors H _ _ n hn this ?_ ?_ <;> rw [mk_pullback_mumfordBundle_smul _ h, mk_pullback_mumfordBundle_smul _ h] <;> simp [lam_eq _ (w0 _)]
theorem neg_val (x : X.Pt t) : x.1 ≫ negMor X.f X.L = (-x).1 := by
  have := congrArg Subtype.val (map_neg (Pt.res X x.1 x.2) (identityPoint X))
  rw [show Pt.res X x.1 x.2 (identityPoint X) = x from Subtype.ext (Category.comp_id _)] at this
  exact this
theorem nrm_iff (a : O) (h : Inv M) : Nrm X i a M ↔ ev X.f h (-identityPoint X) = ev X.f h (identityPoint X) ∧
    ev X.f h (i a • identityPoint X) = ev X.f h (i (star a) • identityPoint X) := by
  refine and_congr ((lIso_iff_ev_eq (h.pullback _) h).trans ?_) ((lIso_iff_ev_eq (h.pullback _) (h.pullback _)).trans ?_)
  · rw [ev_pullback X.f h _ _ _ _ (neg_val (identityPoint X))]
  · rw [ev_smul X.f h, ev_smul X.f h]
theorem uniq (a : O) (t₀ : ℤ) (ho : Odd t₀) (ha : a + star a = t₀) (h : Inv M) (h' : Inv M')
    (e : SameCl X M M') (n : Nrm X i a M) (n' : Nrm X i a M') : LocallyIsomorphicOnBase X M M' := by
  let ν : X.Pt X.f →+ Pic X.f := AddMonoidHom.mk' (fun x => ev X.f h x - ev X.f h' x) fun x y => by
    have := same_pts X.f (w0 _) h h' e x y
    unfold Lam at this
    rw [sub_sub, sub_sub, sub_eq_sub_iff_sub_eq_sub] at this
    rw [this]; abel
  have two : ∀ x, ν x + ν x = 0 := fun x => by
    have h1 := ev_eq_of_lIso X.f (w0 _) (h.pullback _) h n.1 x
    have h2 := ev_eq_of_lIso X.f (w0 _) (h'.pullback _) h' n'.1 x
    rw [ev_pullback X.f h _ _ _ _ (neg_val x)] at h1
    rw [ev_pullback X.f h' _ _ _ _ (neg_val x)] at h2
    have : ν (-x) = ν x := congrArg₂ (· - ·) h1 h2
    rw [map_neg] at this
    exact (neg_eq_iff_add_eq_zero.1 this)
  have h3 : ν (i a • identityPoint X) = ν (i (star a) • identityPoint X) :=
    congrArg₂ (· - ·) ((nrm_iff i a h).1 n).2 ((nrm_iff i a h').1 n').2
  have h4 := two (i a • identityPoint X)
  nth_rewrite 2 [h3] at h4
  obtain ⟨m, rfl⟩ := ho
  rw [← map_add, ← add_smul, ← map_add, ha, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul, add_smul, mul_comm,
    mul_smul, two_smul, two, smul_zero, zero_add, one_smul] at h4
  exact (lIso_iff_ev_eq h h').2 (sub_eq_zero.1 h4)
theorem exist (a : O) (t₀ : ℤ) (ho : Odd t₀) (ha : a + star a = t₀) (h : Inv M) (e : Ros X i M) :
    ∃ M', Inv M' ∧ SameCl X M M' ∧ Nrm X i a M' := by
  obtain ⟨m, rfl⟩ := ho
  have h' := (inv_mumfordBundle h).pullback (pr (identityPoint X) (i (a - m) • identityPoint X))
  have hev : ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t), ev t h' x = lam t (w0 _) h x (i (a - m) • x) := by
    intro T t x
    unfold ev
    rw [mk_pullback_pullback t _ _ _ rfl _ _ ((inv_mumfordBundle h).pullback _)]
    refine mk_pullback_mumfordBundle_eq_lam t h _ _ _ ?_ ?_ _
    · rw [Category.assoc, prodPoint_fst]; exact Category.comp_id _
    · rw [Category.assoc, prodPoint_snd, smul_val, smul_val, ← Category.assoc]; exact congrArg (· ≫ _) (Category.comp_id _)
  have h1 : (a - m) + star (a - m) = 1 := by
    rw [star_sub, star_intCast, sub_add_sub_comm, ha]; push_cast; rw [two_mul]; abel
  refine ⟨_, h', (same_iff h h').2 ?_, (nrm_iff i a h').2 ⟨?_, ?_⟩⟩
  · have h2 := Lam_smul_right_eq_Lam_star_smul_left i (t0 X) (w0 _) h e (a - m) (p2 X) (p1 X)
    rw [Lam_comm _ h _ (p1 X), lam_eq _ (w0 _), lam_eq _ (w0 _)] at h2
    conv_rhs => unfold Lam
    conv_lhs => rw [← one_smul (End X) (p2 X), ← map_one i, ← h1, map_add, add_smul, lam_eq _ (w0 _), map_add, ← h2]
    simp only [hev, smul_add, map_add, AddMonoidHom.add_apply]
    abel
  · simp only [hev, smul_neg, map_neg, AddMonoidHom.neg_apply, neg_neg]
  · have h2 := Lam_smul_right_eq_Lam_star_smul_left i X.f (w0 _) h e (star a) (identityPoint X) (i (a - m) • i a • identityPoint X)
    have h3 := Lam_smul_right_eq_Lam_star_smul_left i X.f (w0 _) h e a (identityPoint X) (i (a - m) • i (star a) • identityPoint X)
    rw [star_star] at h2
    rw [hev, hev, ← lam_eq, ← lam_eq, ← h2, ← h3]
    simp only [← mul_smul, ← map_mul]
    have c1 : Commute a (star a) := by
      rw [eq_sub_of_add_eq' ha]; exact (Int.commute_cast _ _).sub_right (Commute.refl a)
    have c2 : Commute (a - m) (star a) := c1.sub_left (Int.cast_commute _ _)
    have c3 : Commute (a - m) a := (Commute.refl a).sub_left (Int.cast_commute _ _)
    rw [c2.eq, c3.eq, ← mul_assoc, ← mul_assoc, c1.eq]
end UnitaryShimuraModels.RosatiCalculusLemmas
open UnitaryShimuraModels.RosatiCalculusLemmas UnitaryShimuraModels.AbS in
theorem UnitaryShimuraModels.rosatiCalculus_of_clCalc (H : UnitaryShimuraModels.ClCalc) : UnitaryShimuraModels.RosatiCalculus := by
  intro R _ _ g X O _ _ i
  refine ⟨fun M M' h h' e r => (rosati_iff_mumfordClass i h').2 fun b => ?_,
    fun M n h hn => ⟨ros_of_ros_tp i H h n hn, fun r => (rosati_iff_mumfordClass i (inv_tensorPower h n)).2 fun b => ?_⟩,
    fun M c h r T _ _ x => ?_, fun M c n h r hc => (same_iff (h.pullback _) (inv_tensorPower h n)).2 ?_,
    fun a t₀ _ ho ha => ⟨fun M M' => uniq i a t₀ ho ha, fun M n h hn => ?_, fun M => exist i a t₀ ho ha⟩⟩
  · rw [← same_pts _ (w0 _) h h' e, ← same_pts _ (w0 _) h h' e]; exact (rosati_iff_mumfordClass i h).1 r b
  · rw [mumfordClass_tensorPower _ h, mumfordClass_tensorPower _ h, (rosati_iff_mumfordClass i h).1 r b]
  · refine (memKernel_iff_mumfordClass_eq_zero (h.pullback _) x).trans (Iff.trans ?_ (memKernel_iff_mumfordClass_eq_zero h _).symm)
    have := Lam_smul_right_eq_Lam_star_smul_left i _ rfl h r (star c) (q1 X _) (i c • Pt.res X (pullback.snd X.f _) rfl x)
    rw [star_star, ← mul_smul, ← map_mul] at this
    rw [Lam_smul _ h, ← this, ← Hom.app_res]; rfl
  · have := Lam_smul_right_eq_Lam_star_smul_left i _ (w0 _) h r (star c) (p1 X) (i c • p2 X)
    rw [star_star, ← mul_smul, ← map_mul, hc, map_natCast, Nat.cast_smul_eq_nsmul, lam_eq _ (w0 _), map_nsmul] at this
    rw [Lam_smul _ h, mumfordClass_tensorPower _ h, ← this]; rfl
  · have := (nrm_iff i a h).1 hn
    refine (nrm_iff i a (inv_tensorPower h n)).2 ?_
    simp only [ev_tensorPower _ h, this.1, this.2, and_self]
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation
noncomputable section
namespace UnitaryShimuraModels.RosatiCalculusLemmas
open AbS RelativeGroupLaw
section
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {X : AbS R g} {φ : Sp R' ⟶ Sp R} {M M₀ : X.A.Modules}
theorem memKernel_iff_nsmul_of_sameCl (h : Inv M) (h₀ : Inv M₀) {t : ℕ} (e : SameCl X M (tp M₀ t)) (x : X.Pt φ) :
    MemKernel X.f X.L M φ x ↔ MemKernel X.f X.L M₀ φ (t • x) := by
  rw [memKernel_iff_mumfordClass_eq_zero h, memKernel_iff_mumfordClass_eq_zero h₀, same_pts _ rfl h (inv_tensorPower h₀ t) e, mumfordClass_tensorPower _ h₀, map_nsmul, lam_eq _ rfl,
    lam_eq _ rfl, map_nsmul]
theorem memKernel_nsmul (h : Inv M) (t : ℕ) (x : X.Pt φ) (hx : MemKernel X.f X.L M φ x) :
    MemKernel X.f X.L M φ (t • x) := by
  rw [memKernel_iff_mumfordClass_eq_zero h, lam_eq _ rfl] at hx ⊢
  rw [map_nsmul, map_nsmul, hx, smul_zero]
theorem tensorPow_eq {A : SmallScheme₄} (M : A.Modules) : ∀ n, M.tensorPow n = tp M n
  | 0 => rfl
  | n + 1 => congrArg (· ⊗ M) (tensorPow_eq M n)
end
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {g : ℕ} {X : AbS k g} {M M₀ : X.A.Modules}
theorem exists_nsmul_eq_point₃ (n : ℕ) (hn : 0 < n) (y : X.P k) : ∃ x : X.P k, n • x = y := by
  obtain ⟨x, hx⟩ := AlgPoints.exists_nsmul_eq_of_isAlgClosed k X.f X.L X.comm X.bundle n
    (Nat.cast_ne_zero.2 hn.ne') (AlgPoints.ofPoint y)
  exact ⟨AlgPoints.toPoint x, (AlgPoints.toPoint_nsmul n x).symm.trans (congrArg AlgPoints.toPoint hx)⟩
theorem fin_tors (n : ℕ) (hn : 0 < n) : {x : X.P k | n • x = 0}.Finite := by
  have h := natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq X.L X.comm X.bundle g X.dim k n
    (Nat.cast_ne_zero.2 hn.ne')
  have hf : Finite (Submodule.torsionBy ℤ (X.L.AlgPoints X.comm k) (n : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  exact (Set.finite_range fun y : Submodule.torsionBy ℤ (X.L.AlgPoints X.comm k) (n : ℤ) =>
    (AlgPoints.toPoint y.1 : X.P k)).subset fun x hx =>
      ⟨⟨AlgPoints.ofPoint x, (AlgPoints.mem_torsionBy_iff n _).2 hx⟩, rfl⟩
omit [IsAlgClosed k] [CharZero k] in
theorem specMap_algebraMap_eq_id₂ : spm (algebraMap k k) = 𝟙 (Sp k) := Spec.map_id _
omit [CharZero k] in
theorem mem_kernelPts_iff₂ (h : Inv M) (x : X.Pt (𝟙 (Sp k))) : x ∈ kernelPts X.f X.L M ↔ MemKernel X.f X.L M _ x :=
  (mem_kernelPts_iff_nonempty_pullback_sliceAt_mumfordBundle_iso_unit k X.f X.L M h x).trans
    (locIsoOnBase_iff_nonempty_iso_of_field _ _ _).symm
theorem root_prime (h : Inv M) (l : ℕ) (hl : l.Prime) (H : ∀ x : X.P k, l • x = 0 → MemPolarisationKernel X M x) :
    ∃ M₀, Inv M₀ ∧ SameCl X M (tp M₀ l) := by
  have := Fact.mk hl
  have hk : (l : k) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨P, hP, ⟨e⟩, h1, h2⟩ := RiemannForm.exists_pullback_oneProdNsmul_iso_mumfordBundle_of_forall_torsion k X.f X.L
    X.comm X.bundle M h g X.dim l hk fun Q hQ =>
      (memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed k X.f X.L X.comm M h Q).1
        (H _ ((AlgPoints.toPoint_nsmul l Q).symm.trans (congrArg AlgPoints.toPoint hQ)))
  have h3 := RiemannForm.nonempty_pullback_pullbackSymmetry_iso_of_pullback_oneProdNsmul_iso_mumfordBundle k X.f X.L
    X.comm X.bundle M h g X.dim l hk P hP ⟨e⟩ h1 h2
  obtain ⟨N, hN, ⟨e'⟩⟩ := exists_nonempty_iso_mumfordBundle_of_symmetric_of_birigidified_of_two_ne_zero k X.f X.L
    X.comm X.bundle g X.dim two_ne_zero P hP h1 h2 h3
  refine ⟨N, hN, (same_iff h (inv_tensorPower hN l)).2 ?_⟩
  have h4 := map_nsmul (lam (pullback.fst X.f X.f ≫ X.f) (Category.comp_id _).symm hN (p1 X)) l (p2 X)
  refine Eq.trans ?_ (h4.trans (mumfordClass_tensorPower _ hN l _ _ _).symm)
  refine (mk_mumfordBundle h _ (inv_mumfordBundle h)).symm.trans ?_
  refine (mk_iso _ _ ((inv_mumfordBundle hN).pullback _) (e.symm ≪≫ (Scheme.Modules.pullback _).mapIso e')).trans ?_
  have h5 : (l • p2 X).1 = pullback.snd X.f X.f ≫ X.L.schemeNsmul l := X.L.coe_nsmul_eq_comp_schemeNsmul _ l (p2 X)
  rw [← lam_eq]
  exact mk_pullback_mumfordBundle_eq_lam _ hN _ (p1 X) (l • p2 X) (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans h5.symm) _
theorem root (t : ℕ) : ∀ M : X.A.Modules, Inv M → 0 < t → (∀ x : X.P k, t • x = 0 → MemPolarisationKernel X M x) →
    ∃ M₀, Inv M₀ ∧ SameCl X M (tp M₀ t) := by
  induction t using induction_on_primes with
  | zero => intro _ _ h; exact absurd h (lt_irrefl _)
  | one => exact fun M h _ _ => ⟨M, h, (same_iff h (inv_tensorPower h 1)).2 (by rw [mumfordClass_tensorPower _ h, one_smul])⟩
  | prime_mul l t hl ih =>
    intro M h ht H
    obtain ⟨N, hN, e⟩ := root_prime h l hl fun x hx => H x (by rw [mul_comm, mul_smul, hx, smul_zero])
    obtain ⟨N', hN', e'⟩ := ih N hN (Nat.pos_of_mul_pos_left ht) fun x hx => by
      obtain ⟨y, rfl⟩ := exists_nsmul_eq_point₃ l hl.pos x
      exact (memKernel_iff_nsmul_of_sameCl h hN e y).1 (H y (by rw [mul_comm, mul_smul, hx]))
    refine ⟨N', hN', (same_iff h (inv_tensorPower hN' _)).2 ?_⟩
    rw [(same_iff h (inv_tensorPower hN _)).1 e, mumfordClass_tensorPower _ hN, (same_iff hN (inv_tensorPower hN' _)).1 e', mumfordClass_tensorPower _ hN', mumfordClass_tensorPower _ hN',
      mul_smul]
theorem keq (t : ℕ) (h : Inv M) (ht : 0 < t) (H : ∀ x : X.P k, MemPolarisationKernel X M x ↔ t • x = 0) : KEq X M t := by
  obtain ⟨N, hN, e⟩ := root t M h ht fun x => (H x).2
  have h1 : ∀ x : X.Pt (spm (algebraMap k k)), MemKernel X.f X.L N _ x → x = 0 := fun x hx => by
    obtain ⟨y, rfl⟩ := exists_nsmul_eq_point₃ t ht x
    exact (H y).1 ((memKernel_iff_nsmul_of_sameCl h hN e y).2 hx)
  rw [specMap_algebraMap_eq_id₂] at h1
  have kt := kernelTrivial_of_forall_mem_kernelPts_eq_one_of_charZero k X.f X.L X.comm X.bundle N hN
    fun x hx => h1 x ((mem_kernelPts_iff₂ hN x).1 hx)
  intro T _ _ x
  refine (memKernel_iff_nsmul_of_sameCl h hN e x).trans ⟨kt T _ _, fun hx => ?_⟩
  rw [hx, memKernel_iff_mumfordClass_eq_zero hN, map_zero, lam_eq _ rfl, map_zero]
theorem pos_root (t s : ℕ) (h : Inv M) (h₀ : Inv M₀) (ht : 0 < t) (hs : 0 < s) (K : KEq X M s)
    (e : SameCl X M (tp M₀ t)) : Pos X M ↔ Pos X M₀ := by
  have ht' := inv_tensorPower h₀ t
  have f1 : {x : X.Pt (spm (algebraMap k k)) | MemKernel X.f X.L M₀ _ (t • x)}.Finite :=
    (fin_tors s hs).subset fun x hx => (K k x).1 ((memKernel_iff_nsmul_of_sameCl h h₀ e x).2 hx)
  rw [specMap_algebraMap_eq_id₂] at f1
  have f2 : (kernelPts X.f X.L M₀).Finite := f1.subset fun x hx => memKernel_nsmul h₀ t x ((mem_kernelPts_iff₂ h₀ x).1 hx)
  have f3 : (kernelPts X.f X.L (tp M₀ t)).Finite := f1.subset fun x hx =>
    (memKernel_iff_nsmul_of_sameCl ht' h₀ ((same_iff ht' ht').2 rfl) x).1 ((mem_kernelPts_iff₂ ht' x).1 hx)
  have hP := h.tensor_monoidalV2 (inv_dual ht')
  have pz : InPicZero X.f X.L (M ⊗ Scheme.Modules.dual (tp M₀ t)) := by
    rw [inPicZero_iff_nonempty_mumfordBundle_iso_unit k X.f X.L X.comm X.bundle _ hP,
      ← locIsoOnBase_iff_nonempty_iso_of_field (pullback.fst X.f X.f ≫ X.f), ← mk_eq (inv_mumfordBundle hP) (inv_unit _),
      mk_mumfordBundle hP, mk_unit]
    have := (same_iff h ht').1 e
    unfold Lam at this ⊢
    simp only [ev_tensor _ h (inv_dual ht') hP, ev_dual _ ht']
    rw [← sub_eq_zero.2 this]; abel
  obtain ⟨ε⟩ : Nonempty (M ≅ tp M₀ t ⊗ (M ⊗ Scheme.Modules.dual (tp M₀ t))) := by
    rw [← locIsoOnBase_iff_nonempty_iso_of_field X.f, ← mk_eq h (ht'.tensor_monoidalV2 hP), mk_tensor _ ht' hP,
      mk_tensor _ h (inv_dual ht'), mk_dual _ ht']
    abel
  constructor
  · intro p k' _ _ sk
    exact geomFibreH0Finrank_pos_of_iso_tensorPow_tensor_of_inPicZero_of_kernelPts_finite k X.f X.L X.comm X.bundle
      g X.dim M₀ h₀ f2 t ht _ pz M (by rw [tensorPow_eq]; exact ε) p k' sk
  · intro p
    refine pos_iso X (ht'.tensor_monoidalV2 hP) h ε.symm fun k' _ _ sk => ?_
    rw [geomFibreH0Finrank_tensor_eq_of_inPicZero_of_kernelPts_finite k X.f X.L X.comm X.bundle g X.dim _ ht' f3 _ pz]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    exact pos_tensorPower_succ X h₀ p n k' sk
end UnitaryShimuraModels.RosatiCalculusLemmas
open UnitaryShimuraModels.RosatiCalculusLemmas in
theorem UnitaryShimuraModels.root_holds₃ : UnitaryShimuraModels.Root := fun _ _ _ _ _ _ =>
  ⟨fun M t => root t M, fun _ t => keq t, fun _ _ t s => pos_root t s⟩
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
namespace Obj
variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g} {X' : AbS S g} {φ : R →+* S}
  {gA : X'.A ⟶ X.A}
def pu (hb : IsBC φ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp S) (u : T ⟶ Sp R) (hu : t' ≫ spm φ = u) :
    X'.Pt t' →+ X.Pt u :=
  AddMonoidHom.mk' (fun x => ⟨x.1 ≫ gA, by rw [Category.assoc, hb.pb.w, ← Category.assoc, x.2, hu]⟩)
    fun x y => by subst hu; exact Subtype.ext (hb.add t' x y)
variable (hb : IsBC φ X X' gA)
include hb
theorem pushforwardPoint_val {T : SmallScheme₄} (t' : T ⟶ Sp S) (u : T ⟶ Sp R) (hu : t' ≫ spm φ = u) (x : X'.Pt t') :
    (pu hb t' u hu x).1 = x.1 ≫ gA := rfl
theorem pushforwardPoint_injective {T : SmallScheme₄} (t' : T ⟶ Sp S) (u : T ⟶ Sp R) (hu : t' ≫ spm φ = u) :
    Function.Injective (pu hb t' u hu) := fun x y h =>
  Subtype.ext (hb.pb.hom_ext (congrArg Subtype.val h) (by rw [x.2, y.2]))
theorem exists_pu_eq {T : SmallScheme₄} (t' : T ⟶ Sp S) (u : T ⟶ Sp R) (hu : t' ≫ spm φ = u) (y : X.Pt u) :
    ∃ x, pu hb t' u hu x = y :=
  ⟨⟨hb.pb.lift y.1 t' (by rw [y.2, hu]), hb.pb.lift_snd _ _ _⟩, Subtype.ext (hb.pb.lift_fst _ _ _)⟩
theorem pairing_pushforwardPoint (c : Pic X.A) {T : SmallScheme₄} (t' : T ⟶ Sp S) (u : T ⟶ Sp R) (hu : t' ≫ spm φ = u)
    (x y : X'.Pt t') : bil (pbc gA c) x y = bil c (pu hb t' u hu x) (pu hb t' u hu y) := by
  subst hu; exact bil_push hb c x y
omit hb
theorem pairing_eq_zero_iff_nsmul_eq_zero {L : X.A.Modules} (hL : Inv L) {t : ℕ} (hk : KEq X L t) {S' : Type} [CommRing S']
    (t0 : Sp S' ⟶ Sp R) (x : X.Pt t0) :
    (∀ (Z : SmallScheme₄) (ψ : Z ⟶ Sp S') (u : Z ⟶ Sp R) (h : ψ ≫ t0 = u) (y : X.Pt u),
      bil (cl L hL) y (Pt.res X ψ h x) = 0) ↔ t • x = 0 := by
  obtain ⟨f, rfl⟩ : ∃ f, t0 = Spec.map f := ⟨Spec.preimage t0, (Spec.map_preimage t0).symm⟩
  let := f.hom.toAlgebra
  refine Iff.trans ?_ (hk S' x)
  rw [inK_iff_pairing_eq_zero hL]
  exact ⟨fun H Z ψ y => H Z ψ _ rfl y, fun H Z ψ u h y => by subst h; exact H Z ψ y⟩

theorem pairing_baseChange (hb : IsBC φ X X' gA) {L : X.A.Modules} {L' : X'.A.Modules} (hL : Inv L) (hL' : Inv L')
    (hi : LocallyIsomorphicOnBase X' (pb gA L) L') {Z : SmallScheme₄} {v : Z ⟶ Sp S} {u : Z ⟶ Sp R} (hu : v ≫ spm φ = u) (y z : X'.Pt v) :
    bil (cl L' hL') y z = bil (cl L hL) (pu hb v u hu y) (pu hb v u hu z) := by
  rw [← pairing_pushforwardPoint hb, ← cl_pullback₂ gA hL (invertible_pullback gA hL), ← sub_eq_zero, ← bil_sub]
  exact bil_of_mem_loc ((locIso_iff _ hL' (invertible_pullback gA hL)).1 ((Polarisation.LocIsoOnBase.equivalence _).symm hi)) y z
theorem kEq_of_isBC_of_lIso (hb : IsBC φ X X' gA) {L : X.A.Modules} {L' : X'.A.Modules} {t : ℕ} (hL : Inv L) (hL' : Inv L')
    (hi : LocallyIsomorphicOnBase X' (pb gA L) L') (hk : KEq X L t) : KEq X' L' t := by
  intro T _ _ x
  have e2 : t • x = 0 ↔ t • pu hb _ _ rfl x = 0 := by
    rw [← map_nsmul, ← map_zero (pu hb _ _ rfl), (pushforwardPoint_injective hb _ _ rfl).eq_iff]
  rw [inK_iff_pairing_eq_zero hL' x, e2, ← pairing_eq_zero_iff_nsmul_eq_zero hL hk]
  constructor
  · intro H Z ψ u h y
    obtain ⟨y', rfl⟩ := exists_pu_eq hb (ψ ≫ spm (algebraMap S T)) u ((Category.assoc _ _ _).trans h) y
    have := H Z ψ y'
    rw [pairing_baseChange hb hL hL' hi ((Category.assoc _ _ _).trans h)] at this
    convert this using 2
    first | exact Subtype.ext (Category.assoc _ _ _) | exact Subtype.ext (Category.assoc _ _ _).symm
  · intro H Z ψ y
    rw [pairing_baseChange hb hL hL' hi rfl]
    have := H Z ψ _ (by rw [← Category.assoc]) (pu hb _ ((ψ ≫ spm (algebraMap S T)) ≫ spm φ) rfl y)
    convert this using 2
    first | exact Subtype.ext (Category.assoc _ _ _) | exact Subtype.ext (Category.assoc _ _ _).symm
end Obj
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels.Hf
open AbS Cl
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc
variable {S : Type} [CommRing S] {g g' : ℕ}
def IsHomAfterBaseChange (X : AbS S g) (Y : AbS S g') {S' : Type} [CommRing S'] (s : Sp S' ⟶ Sp S) (φ : pullback X.f s ⟶ Y.A)
    (hφ : φ ≫ Y.f = pullback.snd X.f s ≫ s) : Prop :=
  ∀ (T : Scheme.{0}) (t' : T ⟶ Sp S') (P Q : SchemeHomOver (t' ≫ s) X.f),
    pullback.lift (X.L.mul (t' ≫ s) P Q).1 t' (X.L.mul (t' ≫ s) P Q).2 ≫ φ =
      (Y.L.mul (t' ≫ s)
        ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1
section
variable {X : AbS S g} {Y : AbS S g'} {T : Type} [CommRing T] {σ : S →+* T} {X' : AbS T g} {Y' : AbS T g'}
  {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY)
theorem lift_push {Z : SmallScheme₄} {t : Z ⟶ Sp T} (x : X'.Pt t) :
    pullback.lift (push hX t x).1 t (push hX t x).2 = x.1 ≫ hX.pb.isoPullback.hom := by
  apply pullback.hom_ext
  · simp [push_val]
  · simp [x.2]
include hY in
theorem isHomAfterBaseChange_iff (m : pullback X.f (spm σ) ⟶ Y.A) (hm) (a : Y'.Pt X'.f)
    (h : hX.pb.isoPullback.hom ≫ m = a.1 ≫ gY) : IsHomAfterBaseChange X Y (spm σ) m hm ↔ IsHom X' Y' a := by
  have k : ∀ (Z : SmallScheme₄) (t : Z ⟶ Sp T) (x : X'.Pt t),
      pullback.lift (push hX t x).1 t (push hX t x).2 ≫ m = (push hY t (Pt.res Y' x.1 x.2 a)).1 := fun Z t x => by
    rw [lift_push, Category.assoc, h, push_val, Pt.res_val, Category.assoc]
  constructor
  · intro H Z t x y
    apply Obj.pushforwardPoint_injective hY t _ rfl
    apply Subtype.ext
    change (push hY t _).1 = (push hY t _).1
    rw [map_add, ← k]
    have := H Z t (push hX t x) (push hX t y)
    refine Eq.trans ?_ (this.trans ?_)
    · congr 2; exact congrArg Subtype.val (map_add (push hX t) x y)
    · exact AbelianSchemeRigidity.mul_congr' _ rfl _ _ _ _ (k _ _ _) (k _ _ _)
  · intro H Z t P Q
    obtain ⟨x, rfl⟩ := push_surj hX t P
    obtain ⟨y, rfl⟩ := push_surj hX t Q
    have := k Z t (x + y)
    rw [H t x y, map_add (push hY t)] at this
    refine Eq.trans ?_ (this.trans ?_)
    · congr 2; exact (congrArg Subtype.val (map_add (push hX t) x y)).symm
    · exact AbelianSchemeRigidity.mul_congr' _ rfl _ _ _ _ (k _ _ _).symm (k _ _ _).symm
end
theorem IsHomAfterBaseChange.bc {X : AbS S g} {Y : AbS S g'} {T T' : Type} [CommRing T] [CommRing T'] {s : Sp T ⟶ Sp S}
    {s' : Sp T' ⟶ Sp S} (w : Sp T' ⟶ Sp T) (hs : w ≫ s = s') {m : pullback X.f s ⟶ Y.A} {hm} (H : IsHomAfterBaseChange X Y s m hm)
    (h1 h2) : IsHomAfterBaseChange X Y s' (pullback.lift (pullback.fst X.f s') (pullback.snd X.f s' ≫ w) h1 ≫ m) h2 := by
  subst hs
  intro Z t P Q
  have k : ∀ (a : Z ⟶ X.A) (h), pullback.lift a t h ≫ pullback.lift (pullback.fst X.f (w ≫ s))
      (pullback.snd X.f (w ≫ s) ≫ w) h1 ≫ m = pullback.lift a (t ≫ w) (h.trans (Category.assoc _ _ _).symm) ≫ m := by
    intro a h
    rw [← Category.assoc]; congr 1
    apply pullback.hom_ext <;> simp
  have := H Z (t ≫ w) ⟨P.1, P.2.trans (Category.assoc _ _ _).symm⟩ ⟨Q.1, Q.2.trans (Category.assoc _ _ _).symm⟩
  rw [k]
  refine Eq.trans ?_ (this.trans ?_)
  · congr 2 <;> exact AbelianSchemeRigidity.mul_congr' _ (Category.assoc _ _ _).symm _ _ _ _ rfl rfl
  · exact AbelianSchemeRigidity.mul_congr' _ (Category.assoc _ _ _) _ _ _ _ (k _ _).symm (k _ _).symm

structure HomScheme (X : AbS S g) (Y : AbS S g') where
  H : SmallScheme₄
  π : H ⟶ Sp S
  Rep : ∀ {T : Type} [CommRing T] (_ : S →+* T) (_ : Sp T ⟶ H) {X' : AbS T g} {Y' : AbS T g'} (_ : X'.A ⟶ X.A)
    (_ : Y'.A ⟶ Y.A) (_ : Hom X' Y'), Prop
  sep : IsSeparated π
  lft : LocallyOfFiniteType π
  ovr : ∀ {T : Type} [CommRing T] {σ : S →+* T} {z} {X' : AbS T g} {Y' : AbS T g'} {gX gY} {Φ : Hom X' Y'},
    Rep σ z gX gY Φ → z ≫ π = spm σ
  r2 : ∀ {T : Type} [CommRing T] {σ : S →+* T} {X' : AbS T g} {Y' : AbS T g'} {gX gY}, IsBC σ X X' gX →
    IsBC σ Y Y' gY → ∀ z, z ≫ π = spm σ → ∃ Φ : Hom X' Y', Rep σ z gX gY Φ
  r3 : ∀ {T : Type} [CommRing T] {σ : S →+* T} {X' : AbS T g} {Y' : AbS T g'} {gX gY}, IsBC σ X X' gX →
    IsBC σ Y Y' gY → ∀ Φ : Hom X' Y', ∃ z, Rep σ z gX gY Φ
  r4 : ∀ {T : Type} [CommRing T] {σ : S →+* T} {X' : AbS T g} {Y' : AbS T g'} {gX gY}, IsBC σ X X' gX →
    IsBC σ Y Y' gY → ∀ {z z'} {Φ Φ' : Hom X' Y'}, Rep σ z gX gY Φ → Rep σ z' gX gY Φ' → (z = z' ↔ Φ = Φ')
  r5 : ∀ {T T' : Type} [CommRing T] [CommRing T'] {σ : S →+* T} {τ : T →+* T'} {X' : AbS T g} {Y' : AbS T g'}
    {gX gY} {X'' : AbS T' g} {Y'' : AbS T' g'} {hX hY} {z} {Φ : Hom X' Y'} {Φ' : Hom X'' Y''},
    IsBC σ X X' gX → IsBC τ X' X'' hX → Hom.m Φ' ≫ hY = hX ≫ Hom.m Φ → Rep σ z gX gY Φ →
    Rep (τ.comp σ) (spm τ ≫ z) (hX ≫ gX) (hY ≫ gY) Φ'
  piece : ∀ (Ω : Type) [Field Ω] (z : Sp Ω ⟶ H), ∃ U : H.Opens, IsClosed (U : Set H) ∧ QuasiCompact (U.ι ≫ π) ∧
    Set.range z ⊆ U

theorem exists_homScheme (X : AbS S g) (Y : AbS S g') (L : X.A.Modules) (hL : Inv L)
    (hL' : Scheme.Modules.ClosedImmersionBySections L X.f) (N : Y.A.Modules) (hN : Inv N)
    (hN' : Scheme.Modules.ClosedImmersionBySections N Y.f) : Nonempty (HomScheme X Y) := by
  obtain ⟨H, π, pt, h1, h2, h3, h4, h5, -, -, h6⟩ :=
    RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections S X.f Y.f X.L Y.L
      X.comm Y.comm X.bundle Y.bundle L hL hL' N hN hN'
  refine ⟨⟨H, π, fun {T} _ σ z X' Y' gX gY Φ => ∃ m hm, IsHomAfterBaseChange X Y (spm σ) m hm ∧ (pt T (spm σ) m hm).1 = z ∧
    ∀ e : X'.A ⟶ pullback X.f (spm σ), e ≫ pullback.fst _ _ = gX → e ≫ pullback.snd _ _ = X'.f →
      e ≫ m = Hom.m Φ ≫ gY, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro T _ σ z X' Y' gX gY Φ ⟨m, hm, -, rfl, -⟩
    exact (pt T _ m hm).2
  · intro T _ σ X' Y' gX gY hX hY z hz
    obtain ⟨m, hm, hh, e⟩ := h2 T (spm σ) ⟨z, hz⟩
    let a : Y'.Pt X'.f := ⟨hY.pb.lift (hX.pb.isoPullback.hom ≫ m) X'.f (by simp [hm]), hY.pb.lift_snd _ _ _⟩
    have ha : hX.pb.isoPullback.hom ≫ m = a.1 ≫ gY := (hY.pb.lift_fst _ _ _).symm
    refine ⟨⟨a, (isHomAfterBaseChange_iff hX hY m hm a ha).1 hh⟩, m, hm, hh, congrArg Subtype.val e, fun e h h' => ?_⟩
    rw [show e = hX.pb.isoPullback.hom from pullback.hom_ext (by simpa using h) (by simpa using h')]
    exact ha
  · intro T _ σ X' Y' gX gY hX hY Φ
    have hm : (hX.pb.isoPullback.inv ≫ Hom.m Φ ≫ gY) ≫ Y.f = pullback.snd X.f (spm σ) ≫ spm σ := by
      simp only [Category.assoc]
      rw [hY.pb.w, reassoc_of% (Hom.over Φ), IsPullback.isoPullback_inv_snd_assoc]
    refine ⟨_, _, hm, (isHomAfterBaseChange_iff hX hY _ hm Φ.1 (by simp)).2 Φ.2, rfl, fun e h h' => ?_⟩
    rw [show e = hX.pb.isoPullback.hom from pullback.hom_ext (by simpa using h) (by simpa using h')]
    simp
  · rintro T _ σ X' Y' gX gY hX hY z z' Φ Φ' ⟨m, hm, hh, rfl, e⟩ ⟨m', hm', hh', rfl, e'⟩
    have e1 := e hX.pb.isoPullback.hom (by simp) (by simp)
    have e2 := e' hX.pb.isoPullback.hom (by simp) (by simp)
    constructor
    · intro h
      have := h3 T _ m m' hm hm' hh hh' (Subtype.ext h)
      subst this
      exact Hom.ext' (hY.pb.hom_ext (e1.symm.trans e2) ((Hom.over Φ).trans (Hom.over Φ').symm))
    · rintro rfl
      have : m = m' := (cancel_epi _).1 (e1.trans e2.symm)
      subst this; rfl
  · rintro T T' _ _ σ τ X' Y' gX gY X'' Y'' hX hY z Φ Φ' b1 b2 hc ⟨m, hm, hh, rfl, e⟩
    refine ⟨_, _, hh.bc (spm τ) (specMap_comp_eq₁₃ σ τ).symm _ _, h1 T T' τ _ _ (specMap_comp_eq₁₃ σ τ).symm m hm, fun e' h h' => ?_⟩
    rw [reassoc_of% hc, ← e b1.pb.isoPullback.hom (by simp) (by simp), ← Category.assoc e', ← Category.assoc hX]
    congr 1
    apply pullback.hom_ext
    · simp [h]
    · simp [reassoc_of% h', b2.pb.w]
  · intro Ω _ z
    obtain ⟨m, hm, hh, e⟩ := h2 Ω (z ≫ π) ⟨z, rfl⟩
    have hI : Inv (pb (pullback.fst X.f (z ≫ π)) L ⊗ pb m N) := inv_tensor (invertible_pullback _ hL) (invertible_pullback _ hN)
    obtain ⟨U, u1, u2, u3⟩ := h6 (Polynomial.X ^ g * Polynomial.C
      ((Scheme.Modules.geomFibreH0Finrank (pullback.snd X.f (z ≫ π)) (pb (pullback.fst X.f (z ≫ π)) L ⊗ pb m N) Ω
        (RingHom.id Ω) : ℕ) : ℚ))
    refine ⟨U, u1, u2, ?_⟩
    have := (u3 Ω _ m hm hh).2 fun k _ _ sk => ⟨1, fun d hd => by
      haveI := X.bundle.proper
      rw [RelativeGroupLaw.geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections S X.f Y.f
        X.L Y.L X.comm Y.comm X.bundle Y.bundle L hL hL' N hN hN' g X.dim Ω _ m hm hh k sk d hd,
        ← Scheme.Modules.geomFibreH0Finrank_comp_eq _ _ hI Ω k (RingHom.id Ω) sk]
      simp⟩
    rwa [e] at this
end UnitaryShimuraModels.Hf
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
namespace Obj
variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g} {X' : AbS S g} {φ : R →+* S}
  {gA : X'.A ⟶ X.A}
theorem exists_endRingHom_baseChange (bh : HomBaseChange) (hb : IsBC φ X X' gA) :
    ∃ e : End X →+* End X', ∀ u, Hom.m (End.h (e u)) ≫ gA = gA ≫ Hom.m (End.h u) := by
  obtain ⟨b, hbb⟩ := bh R S φ g g X X' gA X X' gA hb hb
  refine ⟨⟨⟨⟨fun u => b u, ?_⟩, ?_⟩, b.map_zero, b.map_add⟩, fun u => (hbb u).1⟩
  · exact ((hbb (1 : End X)).2 (1 : End X') ((Category.id_comp gA).trans (Category.comp_id gA).symm)).symm
  · intro u v
    refine ((hbb (u * v)).2 (@HMul.hMul (End X') (End X') (End X') _ (b u) (b v)) ?_).symm
    show (Hom.m (b v) ≫ Hom.m (b u)) ≫ gA = gA ≫ (Hom.m (End.h v) ≫ Hom.m (End.h u))
    rw [Category.assoc, (hbb u).1, ← Category.assoc, (hbb v).1, Category.assoc]
theorem locIsoOnBase_congr {A : SmallScheme₄} (f : A ⟶ Sp S) {M M' N N' : A.Modules} (hM : Inv M) (hM' : Inv M')
    (hN : Inv N) (hN' : Inv N') (e1 : Nonempty (M ≅ M')) (e2 : Nonempty (N ≅ N'))
    (h : Polarisation.LocIsoOnBase f M N) : Polarisation.LocIsoOnBase f M' N' := by
  rw [locIso_iff f hM hN] at h
  rwa [locIso_iff f hM' hN', ← (cl_eq (h := hM) (h' := hM')).2 e1, ← (cl_eq (h := hN) (h' := hN')).2 e2]
theorem sameCl_of_lIso_of_inv {M M' : X.A.Modules} (hM : Inv M) (hM' : Inv M') (h : LocallyIsomorphicOnBase X M M') : SameCl X M M' :=
  (sameCl_iff hM hM').2 fun _ _ x y => by
    rw [← sub_eq_zero, ← bil_sub]; exact bil_of_mem_loc ((locIso_iff _ hM hM').1 h) x y
theorem ros_of_ros_of_sameCl {O : Type} [Ring O] [StarRing O] (i : O →+* End X) {M M' : X.A.Modules}
    (h : Inv M) (h' : Inv M') (e : SameCl X M M') (r : Ros X i M) : Ros X i M' :=
  (RosatiCalculusLemmas.rosati_iff_mumfordClass i h').2 fun b => by
    rw [← RosatiCalculusLemmas.same_pts _ (RosatiCalculusLemmas.w0 _) h h' e, ← RosatiCalculusLemmas.same_pts _ (RosatiCalculusLemmas.w0 _) h h' e]
    exact (RosatiCalculusLemmas.rosati_iff_mumfordClass i h).1 r b
theorem nrm_of_iso {O : Type} [Ring O] [StarRing O] (i : O →+* End X) (a : O) {M M' : X.A.Modules}
    (h : Inv M) (h' : Inv M') (e : Nonempty (M ≅ M')) (r : Nrm X i a M) : Nrm X i a M' :=
  ⟨locIsoOnBase_congr _ (invertible_pullback _ h) (invertible_pullback _ h') h h' (e.map fun e => (Scheme.Modules.pullback _).mapIso e) e r.1,
    locIsoOnBase_congr _ (invertible_pullback _ h) (invertible_pullback _ h') (invertible_pullback _ h) (invertible_pullback _ h')
      (e.map fun e => (Scheme.Modules.pullback _).mapIso e) (e.map fun e => (Scheme.Modules.pullback _).mapIso e) r.2⟩
end Obj
end UnitaryShimuraModels
end
end
