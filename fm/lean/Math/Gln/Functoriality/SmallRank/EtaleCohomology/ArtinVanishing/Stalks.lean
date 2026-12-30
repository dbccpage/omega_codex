import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem PullbackHypercohomologyAlong.res_congrA {K : D Λ X} {T T' : SmallScheme₂} {a : T ⟶ X} {n : ℤ} (c : PullbackHypercohomologyAlong K a n) {b b' : T' ⟶ T} (e : b = b')
    (a' : T' ⟶ X) (h h') : c.res b a' h = c.res b' a' h' := by subst e; rfl

def smallEt (X : SmallScheme₂) (u : SmallModel.{0} X.AffineEtale) : X.Etale :=
  (Scheme.AffineEtale.Spec X).obj ((equivSmallModel.{0} X.AffineEtale).inverse.obj u)

instance (X : SmallScheme₂) (u) : IsAffine (smallEt X u).left := inferInstanceAs (IsAffine (Spec _))

theorem exists_smallEt {U : SmallScheme₂} [IsAffine U] (h : U ⟶ X) [Etale h] : ∃ (u : _) (c : (smallEt X u).left ⟶ U)
    (c' : U ⟶ (smallEt X u).left), c ≫ h = eh _ ∧ c' ≫ c = 𝟙 U := by
  let W := Scheme.AffineEtale.mk (U.isoSpec.inv ≫ h)
  let e := (Scheme.AffineEtale.Spec X).mapIso ((equivSmallModel.{0} X.AffineEtale).unitIso.app W)
  have e1 : e.hom.left ≫ e.inv.left = 𝟙 _ := by rw [← e_comp_left, e.hom_inv_id]; rfl
  refine ⟨(equivSmallModel.{0} X.AffineEtale).functor.obj W, e.inv.left ≫ U.isoSpec.inv, U.isoSpec.hom ≫ e.hom.left,
    (Category.assoc _ _ _).trans (e_w e.inv), ?_⟩
  calc _ = U.isoSpec.hom ≫ (e.hom.left ≫ e.inv.left) ≫ U.isoSpec.inv :=
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    _ = U.isoSpec.hom ≫ U.isoSpec.inv := congrArg _ ((congrArg (· ≫ _) e1).trans (Category.id_comp _))
    _ = 𝟙 U := U.isoSpec.hom_inv_id

theorem stalk_from_small [IsAffine X] (K : D Λ X) (hK : Bdd K) (x : GPt X) (n : ℤ) (d : PullbackHypercohomologyAlong K x.x n) :
    ∃ (u : _) (b : Sp x.Ω ⟶ (smallEt X u).left) (h : b ≫ eh _ = x.x) (y : PullbackHypercohomologyAlong K (eh (smallEt X u)) n),
      y.res b x.x h = d := by
  obtain ⟨A, _, _, s, r, ⟨I, _, _, F, π, ⟨hc⟩, hF⟩, hs, -⟩ := exists_strLoc x
  obtain ⟨d', rfl⟩ := ((acycMap_sh A r).acyc (DerivedArrowOver.tr_isCartesianOfDegree K _ s x.x hs) ((DerivedArrowOver.cart_isCartesianOfDegree s K).bdd hK) n n
    (by simp)).2 d
  have isAffineOpen_coverInter : ∀ i, IsAffine (F.obj i).left := fun i => by
    have := (hF i).2
    exact isAffine_of_isAffineHom (F.obj i).hom
  have : ∀ i, IsQuasiCompactSeparated (F.obj i).left := fun i => IsQuasiCompactSeparated.of_isAffine
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left := fun a => inferInstance
  obtain ⟨i, y, hy⟩ := lim_surj F (Cone.mk _ π) hc K hK n d'
  have := (hF i).1
  obtain ⟨u, c, c', h1, h2⟩ := exists_smallEt (F.obj i).hom
  let p : Sp A ⟶ (F.obj i).left := (π.app i).left
  have hp : p ≫ (F.obj i).hom = s := Over.w (π.app i)
  have hy' : y.res p s hp = d' := hy
  refine ⟨u, (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) ≫ p) ≫ c', ?_, y.res c _ h1, ?_⟩
  · rw [← h1, Category.assoc, reassoc_of% h2, Category.assoc, hp, hs]
  · rw [PullbackHypercohomologyAlong.res_res, ← hy']
    refine Eq.trans (PullbackHypercohomologyAlong.res_congrA y ?_ _ _ _) (PullbackHypercohomologyAlong.res_res y p s _ x.x hp hs).symm
    rw [Category.assoc, h2, Category.comp_id]

end EtaleCohomologyTheory
