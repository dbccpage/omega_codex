import Gln.GaussianModel.Cohomology.GenericBundles.LineBundleSum
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Hall.Angles.Free Preadditive
open scoped Kronecker

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G} [GradedRing (Deg ω)] {A B : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D] [HasFiniteBiproducts D] (f : A → G) (g : B → G)

abbrev double (p : A × B) : G := f p.1 + g p.2

variable {f g} in
def Ord.tensor (m : Ord ω f) (n : Ord ω g) : Ord ω (double f g) :=
  ⟨m.1 ⊗ₖ n.1, fun a b => by rw [add_sub_add_comm]; exact SetLike.mul_mem_graded (m.2 a.1 b.1) (n.2 a.2 b.2)⟩

theorem Ord.tensor_mul (m m' : Ord ω f) (n n' : Ord ω g) : Ord.tensor m n * Ord.tensor m' n' = Ord.tensor (m * m') (n * n') :=
  Subtype.ext (Matrix.mul_kronecker_mul ..).symm

variable {f g} in
def Ord.inl : Ord ω f →+* Ord ω (double f g) :=
  .mk' ⟨⟨(Ord.tensor · 1), Subtype.ext Matrix.one_kronecker_one⟩, by simp [Ord.tensor_mul]⟩ fun _ _ => Subtype.ext (Matrix.add_kronecker ..)

variable {f g} in
def Ord.inr : Ord ω g →+* Ord ω (double f g) :=
  .mk' ⟨⟨Ord.tensor 1, Subtype.ext Matrix.one_kronecker_one⟩, by simp [Ord.tensor_mul]⟩ fun _ _ => Subtype.ext (Matrix.kronecker_add ..)

structure Twists.Adds (E : Twists ω C D) (T : Twists ω D D) (W : C) (e : ∀ a b, (E.obj (a + b)).obj W ≅ (T.obj a).obj ((E.obj b).obj W)) : Prop where
  natural (a b : G) (v : W ⟶ W) : (E.obj _).map v ≫ (e a b).hom = (e a b).hom ≫ (T.obj a).map ((E.obj b).map v)
  left (a a' b : G) (y : MvPolynomial V ℤ) : E.times _ _ W y ≫ (e a' b).hom = (e a b).hom ≫ T.times a a' _ y
  right (a b b' : G) (y : MvPolynomial V ℤ) : E.times _ _ W y ≫ (e a b').hom = (e a b).hom ≫ (T.obj a).map (E.times b b' W y)

theorem Twists.Adds.exists_iso {E : Twists ω C D} {T W e} (h : E.Adds T W e) : ∃ i : (E.sum (double f g)).obj W ≅ (T.sum f).obj ((E.sum g).obj W),
    (∀ v, (E.sum _).map v ≫ i.hom = i.hom ≫ (T.sum f).map ((E.sum g).map v)) ∧ (∀ m, E.mat _ (m ⊗ₖ 1) W ≫ i.hom = i.hom ≫ T.mat f m _) ∧
      ∀ m, E.mat _ (1 ⊗ₖ m) W ≫ i.hom = i.hom ≫ (T.sum f).map (E.mat g m W) := by
  let X (b) := (E.obj (g b)).obj W
  obtain ⟨i, u, v⟩ : ∃ i : (E.sum (double f g)).obj W ≅ (T.sum f).obj (⨁ X),
      (∀ p, biproduct.ι _ p ≫ i.hom = (e _ _).hom ≫ (T.obj (f p.1)).map (biproduct.ι X p.2) ≫ biproduct.ι (fun a => (T.obj (f a)).obj (⨁ X)) p.1) ∧
      ∀ p, i.inv ≫ biproduct.π _ p = biproduct.π _ p.1 ≫ (T.obj (f p.1)).map (biproduct.π X p.2) ≫ (e _ _).inv := by
    refine ⟨⟨biproduct.desc _, biproduct.lift _, ?_, ?_⟩, fun _ => biproduct.ι_desc .., fun _ => biproduct.lift_π ..⟩
    · refine biproduct.hom_ext' _ _ fun ⟨a, b⟩ => biproduct.hom_ext _ _ fun ⟨c, d⟩ => ?_
      obtain rfl | n := eq_or_ne a c <;> obtain rfl | m := eq_or_ne b d <;> simp [← Functor.map_comp_assoc, biproduct.ι_π_ne, biproduct.ι_π_ne_assoc, X, *]
    · refine .trans ?_ biproduct.total
      rw [biproduct.lift_desc, Fintype.sum_prod_type]
      simp [← Functor.map_comp_assoc, ← comp_sum, ← sum_comp, -Functor.map_comp]
      simp only [← Functor.map_sum, biproduct.total]; simp
  suffices (∀ v, _ = i.hom ≫ (T.sum f).map ((E.sum g).map v) ≫ i.inv) ∧ (∀ m, _ = i.hom ≫ T.mat f m _ ≫ i.inv) ∧ ∀ m, _ = i.hom ≫ (T.sum f).map (E.mat g m W) ≫ i.inv from
    ⟨i, fun v => i.eq_comp_inv.1 ((this.1 v).trans (Category.assoc ..).symm), fun m => i.eq_comp_inv.1 ((this.2.1 m).trans (Category.assoc ..).symm),
      fun m => i.eq_comp_inv.1 ((this.2.2 m).trans (Category.assoc ..).symm)⟩
  refine ⟨?_, ?_, ?_⟩ <;> refine fun m => biproduct.hom_ext' _ _ fun ⟨a, b⟩ => biproduct.hom_ext _ _ fun ⟨c, d⟩ => ?_ <;>
    simp only [Category.assoc, reassoc_of% u, v]
  · obtain rfl | n := eq_or_ne a c <;> obtain rfl | m := eq_or_ne b d <;>
      simp [← Functor.map_comp_assoc, biproduct.ι_π_ne_assoc, ← reassoc_of% h.natural, X, biproduct.ι_π_ne, -Functor.map_comp, *]
  · obtain rfl | m := eq_or_ne b d <;> simp [Twists.mat, ← reassoc_of% T.natural, ← Functor.map_comp_assoc, biproduct.ι_π_ne, ← reassoc_of% h.left, X, *]
  · obtain rfl | n := eq_or_ne a c <;> simp [Twists.mat, ← Functor.map_comp_assoc, biproduct.ι_π_ne_assoc, ← reassoc_of% h.right, X, *]

variable {r : ℕ} (𝔸 : Axes (Deg ω) r) {R : Type} [Ring R] [BigLength R] [PartialOrder G] [IsOrderedAddMonoid G] [Height ω] [Cells 𝔸]

variable (ω R) in
def recast (a n b : G) : GrMod.eval (Deg ω) (ModuleCat.{0} R) b ⟶ GrMod.twistF _ _ n ⋙ GrMod.eval _ _ a := ⟨fun M => M.act b (a + n) 1, fun _ _ f => (f.comm ..).symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem isIso_mate {a n b : G} (h : a + n = b) (W : ModuleCat.{0} R) : IsIso ((mate (recast ω R a n b)).app W) := by
  subst h
  obtain ⟨J, k⟩ : ∃ J, J = (mate (recast ω R a n (a + n))).app W := ⟨_, rfl⟩
  refine k ▸ (GrMod.isIso_iff J).2 fun b => ?_
  have has (d) : (Signs.poly ω (a + n)).Has (b + n) d ↔ (Signs.poly ω a).Has b d := and_congr .rfl (by simp [← add_assoc])
  have e (d) (h : (Signs.poly ω a).Has b d) : Signs.ι _ _ b d ≫ J.app b = (Signs.poly ω (a + n)).ι W (b + n) d := by
    obtain ⟨m, rfl, -⟩ := Signs.has_poly.1 h
    rw [← gen_act, ← gen_act, Category.assoc, J.comm, k]
    exact (gen_lift_assoc ..).trans (((_ ≫= GrMod.act_one ..).trans (Category.comp_id _)) =≫ _)
  refine ⟨Signs.desc _ _ (Signs.ι _ _ b), Signs.hom_ext fun d h => ?_, Signs.hom_ext fun d h => ?_⟩
  · rw [← Category.assoc, e d h]; exact Signs.ι_desc ((has d).2 h) _
  · exact (Signs.ι_desc_assoc h ..).trans (e d ((has d).1 h))

theorem mul_of (y a c) (M : GrMod (Deg ω) (ModuleCat.{0} R)) :
    (𝔸.mul R y a c).app ((𝔸.of R).obj M) ≫ ((𝔸.twistOf R c).app M).hom = ((𝔸.twistOf R a).app M).hom ≫ (𝔸.of R).map ((twistMultiplication _ _ y a c).app M) := by
  let s (a) := (HomologicalComplex.singleMapHomologicalComplex (GrMod.twistF (Deg ω) (ModuleCat.{0} R) a) (.up ℤ) 0).hom.app M
  have e : ((twistMultiplication _ _ y a c).mapHomologicalComplex _).app ((HomologicalComplex.single _ _ 0).obj M) ≫ s c =
    s a ≫ (HomologicalComplex.single _ _ 0).map ((twistMultiplication _ _ y a c).app M) := HomologicalComplex.to_single_hom_ext rfl
  have k := 𝔸.mul_Q_assoc R y (a := a) (b := c) ((HomologicalComplex.single _ _ 0).obj M) ((𝔸.Q R).map (s c))
  have t (a) : ((𝔸.twistOf R a).app M).hom = (𝔸.twistQ R a).hom.app _ ≫ (𝔸.Q R).map (s a) := by with_unfolding_all rfl
  rw [t, t]
  exact k.trans ((_ ≫= ((CommSq.mk e).map (𝔸.Q R)).w).trans (Category.assoc ..).symm)

theorem times_mate {a n c m b : G} (h : a + n = b) (k : c + m = b) (y) (W : ModuleCat.{0} R) :
    (timesFr ω y c a).app W ≫ (mate (recast ω R c m b)).app W = (mate (recast ω R a n b)).app W ≫ (twistMultiplication _ _ (cen y) n m).app _ := by
  have one {a} (h : a = b) : 1 ∈ Deg ω (a - b) := by simpa [h] using SetLike.one_mem_graded (Deg ω)
  refine (lift_comp ..).trans (.trans (congrArg _ ?_) (lift_comp ..).symm)
  refine (Category.assoc ..).trans ((_ ≫= ((mate (recast ω R c m b)).app W).comm c a y).trans ((gen_lift_assoc ..).trans ?_))
  exact gen ω b W ≫= (((Fr ω b).obj W).act_comp (one k) (a + m) y).trans (((Fr ω b).obj W).act_comp (one h) (a + m) y).symm

theorem exists_adds (W : Val R) : ∃ e, (bundles 𝔸 R).Adds (twists 𝔸 R) W e := by
  have sum (a b : G) : -(a + b) + a = -b := by simp
  have one (a b : G) : 1 ∈ Deg ω (-(a + b) + a - -b) := by simpa using SetLike.one_mem_graded (Deg ω)
  let J (a b) := recast ω R (-(a + b)) a (-b)
  have i (a b) : IsIso ((mateO (J a b) (𝔸.twistOf R a)).app W) :=
    have := isIso_mate (ω := ω) (sum a b) W.obj
    (isIso_iff_of_reflects_iso _ (isFin _).ι).1 (IsIso.comp_isIso' ((𝔸.of R).map_isIso ((mate (J a b)).app W.obj)) ((𝔸.twistOf R a).app _).isIso_inv)
  refine ⟨fun a b => @asIso _ _ _ _ _ (i a b), fun a b v => (mateO (J a b) (𝔸.twistOf R a)).naturality v, fun a c b y => ?_,
    fun a b c y => times_mateO (J a c) (J a b) (𝔸.twistOf R a) (fun E => ?_) W⟩
  · refine ObjectProperty.hom_ext _ ?_
    exact (((CommSq.mk (times_mate (sum a b) (sum c b) y W.obj)).map (𝔸.of R)).vert_comp (CommSq.mk (mul_of 𝔸 (cen y) a c ((Fr ω (-b)).obj W.obj))).vert_inv).w
  · exact (E.act_comp (one a c) ..).trans (.trans (by rw [mul_comm]) (E.act_comp' (one a b) _ y).symm)

end GaussianCohomology.Angles
