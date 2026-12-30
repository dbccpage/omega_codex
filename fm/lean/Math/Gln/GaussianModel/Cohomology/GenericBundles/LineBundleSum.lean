import Gln.GaussianModel.Cohomology.GenericBundles.ComplexAction
import Gln.GaussianModel.Cohomology.GenericBundles.Ranks
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Twist
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ConeSectionsCorank

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Free MvPolynomial

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G} [GradedRing (Deg ω)] {A : Type} [Fintype A] [DecidableEq A]
  {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] [HasFiniteBiproducts D] (deg : A → G)

def sumIso [HasFiniteBiproducts C] (Φ : C ⥤ D) [Φ.Additive] {p : Type} [Fintype p] (X : p → C) : Φ.obj (⨁ X) ≅ ⨁ fun a => Φ.obj (X a) := Φ.mapBiproduct _

theorem map_matrix [HasFiniteBiproducts C] (Φ : C ⥤ D) [Φ.Additive] {p q : Type} [Fintype p] [Fintype q] {X : p → C} {Y : q → C} (m : ∀ a b, X a ⟶ Y b) :
    Φ.map (biproduct.matrix m) = (sumIso Φ X).hom ≫ biproduct.matrix (fun a b => Φ.map (m a b)) ≫ (sumIso Φ Y).inv := by
  rw [← Iso.inv_comp_eq, Iso.eq_comp_inv]
  refine biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t => ?_
  have u : biproduct.ι _ s ≫ (sumIso Φ X).inv = Φ.map (biproduct.ι X s) := biproduct.ι_desc ..
  have v : (sumIso Φ Y).hom ≫ biproduct.π _ t = Φ.map (biproduct.π _ t) := biproduct.lift_π ..
  simp [reassoc_of% u, v, ← Functor.map_comp]

variable (ω) in
def Ord : Subring (Matrix A A (MvPolynomial V ℤ)) where
  carrier := {m | ∀ a b, m a b ∈ Deg ω (deg b - deg a)}
  zero_mem' _ _ := zero_mem _
  add_mem' h k a b := add_mem (h a b) (k a b)
  neg_mem' h a b := neg_mem (h a b)
  one_mem' a b := by
    obtain rfl | n := eq_or_ne a b
    · simpa using SetLike.one_mem_graded (Deg ω)
    · exact Matrix.one_apply_ne (α := MvPolynomial V ℤ) n ▸ zero_mem _
  mul_mem' h k a c := sum_mem fun b _ => by simpa using SetLike.mul_mem_graded (h a b) (k b c)

def Ord.single (a b : A) (y : MvPolynomial V ℤ) (h : y ∈ Deg ω (deg b - deg a)) : Ord ω deg := ⟨.single a b y, fun c d => by
  rw [Matrix.single_apply]; split_ifs with e
  exacts [e.1 ▸ e.2 ▸ h, zero_mem _]⟩

variable (ω C D) in
structure Twists where
  obj : G → C ⥤ D
  [additive (a : G) : (obj a).Additive]
  times (a b : G) (W : C) : MvPolynomial V ℤ →+ ((obj a).obj W ⟶ (obj b).obj W)
  natural (a b : G) (y : MvPolynomial V ℤ) {W T : C} (f : W ⟶ T) : (obj a).map f ≫ times a b T y = times a b W y ≫ (obj b).map f
  one (a : G) (W : C) : times a a W 1 = 𝟙 _
  mul {a b : G} (c : G) (W : C) {y : MvPolynomial V ℤ} (z : MvPolynomial V ℤ) : y ∈ Deg ω (b - a) → times a b W y ≫ times b c W z = times a c W (y * z)

namespace Twists

attribute [instance] additive

variable (E : Twists ω C D)

@[simp] theorem times_zero (a b W) : E.times a b W 0 = 0 := AddMonoidHom.map_zero _

@[simp] theorem times_add (a b W y z) : E.times a b W (y + z) = E.times a b W y + E.times a b W z := AddMonoidHom.map_add ..

@[simp] theorem times_sum (a b W) {ι : Type} (s : Finset ι) (y : ι → _) : E.times a b W (∑ i ∈ s, y i) = ∑ i ∈ s, E.times a b W (y i) := map_sum ..

@[reducible] def sum : C ⥤ D where
  obj W := ⨁ fun a => (E.obj (deg a)).obj W
  map f := biproduct.map fun _ => (E.obj _).map f

instance : (E.sum deg).Additive where

def mat (m : Matrix A A (MvPolynomial V ℤ)) (W : C) : (E.sum deg).obj W ⟶ (E.sum deg).obj W := biproduct.matrix fun a b => E.times _ _ W (m a b)

def operates : Operates (Ord ω deg) (E.sum deg) where
  act := .mk' (fun m => ⟨E.mat deg m, fun _ _ f => by ext; simp [mat, natural]⟩) fun _ _ => by ext; simp [mat]
  one := by
    ext W a b
    obtain rfl | n := eq_or_ne b a
    · simp [mat, E.one]
    · simp [mat, n, biproduct.ι_π_ne]
  mul m n := by
    ext W a b
    simp [mat, Matrix.mul_apply, biproduct.lift_desc, fun c z => E.mul (deg a) W z (m.2 b c)]

@[simp] theorem act_app (m W) : ((E.operates deg).act m).app W = E.mat deg m W := rfl

@[reassoc] theorem mat_single (a b y W) : E.mat deg (.single a b y) W = biproduct.π _ a ≫ E.times _ _ W y ≫ biproduct.ι (fun a => (E.obj (deg a)).obj W) b := by
  ext d c
  by_cases p : a = c <;> by_cases q : b = d <;> subst_vars <;> simp [mat, *, biproduct.ι_π_ne, biproduct.ι_π_ne_assoc, Ne.symm]

end Twists

variable {r : ℕ} (𝔸 : Axes (Deg ω) r) (R : Type) [Ring R] [BigLength R]

def cen : MvPolynomial V ℤ →+* Subring.center (MvPolynomial V ℤ) := (RingHom.id _).codRestrict _ fun _ => by simp [Subring.center_eq_top]

def twists : Twists ω (𝔸.Mod R) (𝔸.Mod R) where
  obj a := FinPart.map (𝔸.twist R a)
  times a b X := .mk' (fun y => ObjectProperty.homMk ((𝔸.mul R (cen y) a b).app X.obj)) fun y z =>
    ObjectProperty.hom_ext _ (NatTrans.congr_app (𝔸.mul_of_add R (cen y) (cen z)) _)
  natural _ _ _ _ _ f := ObjectProperty.hom_ext _ ((𝔸.mul ..).naturality f.hom)
  one _ _ := ObjectProperty.hom_ext _ (NatTrans.congr_app (𝔸.mul_of_one R) _)
  mul _ X y z h := ObjectProperty.hom_ext _ (𝔸.mul_comp R (cen y) (cen z) X.obj h)

section

variable {R} (W : ModuleCat.{0} R) {a b c : G} (y z : MvPolynomial V ℤ)

omit [BigLength R]

@[reassoc] theorem gen_timesFr : gen ω b W ≫ ((timesFr ω y a b).app W).app b = gen ω a W ≫ ((Fr ω a).obj W).act a b y := gen_lift _

theorem timesFr_add : (timesFr ω (y + z) a b).app W = (timesFr ω y a b).app W + (timesFr ω z a b).app W := free_ext <| by
  rw [GrMod.add_app, Preadditive.comp_add, gen_timesFr, gen_timesFr, gen_timesFr, map_add, Preadditive.comp_add]

theorem timesFr_one : (timesFr ω 1 a a).app W = 𝟙 _ := free_ext (by rw [gen_timesFr, GrMod.act_one]; rfl)

theorem timesFr_mul (h : y ∈ Deg ω (c - b)) : (timesFr ω y b c).app W ≫ (timesFr ω z a b).app W = (timesFr ω (y * z) a c).app W := free_ext <| by
  rw [GrMod.comp_app, gen_timesFr_assoc, ((timesFr ω z a b).app W).comm b c y, gen_timesFr_assoc, gen_timesFr]
  exact _ ≫= ((Fr ω a).obj W).act_comp' h ..

end

variable [PartialOrder G] [IsOrderedAddMonoid G] [Height ω] [Cells 𝔸]

@[reducible] def bundles : Twists ω (Val R) (𝔸.Mod R) where
  obj a := O 𝔸 R (-a)
  times a b W := .mk' (fun y => (timesO 𝔸 R y (-b) (-a)).app W) fun y z =>
    ObjectProperty.hom_ext _ (((𝔸.of R).congr_map (timesFr_add W.obj y z)).trans (𝔸.of R).map_add)
  natural _ _ _ _ _ f := (timesO ..).naturality f
  one _ W := ObjectProperty.hom_ext _ (((𝔸.of R).congr_map (timesFr_one W.obj)).trans ((𝔸.of R).map_id _))
  mul _ W y z h := ObjectProperty.hom_ext _ (((𝔸.of R).map_comp ..).symm.trans ((𝔸.of R).congr_map (timesFr_mul W.obj y z (by rwa [neg_sub_neg]))))

end GaussianCohomology.Angles
