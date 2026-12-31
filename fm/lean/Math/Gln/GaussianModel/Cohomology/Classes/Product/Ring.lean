import Gln.GaussianModel.Cohomology.Classes.Product.CapProduct
import Gln.GaussianModel.Cohomology.Classes.Product.SiteIndependence

noncomputable section
namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Filter GaussianFoundations.Laurent

variable {k : Type} [Field k] {X Y Z : Variety k} [X.Projective] [Y.Projective] [Z.Projective] {R S : Type} [OpField R] [Algebra k R] [OpField S] [Algebra k S]

abbrev act (f : Map Y X) [f.Linear] : ClassSpace X R →L[ℝ] ClassSpace Y R →L[ℝ] ClassSpace Y R := cap (.sites k R) f

variable (X R) in
@[irreducible] def mulL : ClassSpace X R →L[ℝ] ClassSpace X R →L[ℝ] ClassSpace X R := act (.id X)

variable [X.IsSmooth] (f : Map Y X) [f.Linear]

theorem act_act (x x' : ClassSpace X R) (y : ClassSpace Y R) : act f (act (.id X) x x') y = act f x (act f x' y) := by
  obtain ⟨_, _, d, a, b, c⟩ := exists_reassociation k R
  rw [cap_assoc _ f _ _ _ a b c, cap_def, box_copies]; rfl

theorem mulL_comm (x y : ClassSpace X R) : mulL X R x y = mulL X R y x := by rw [mulL, cap_comm, cap_def, box_sites_symm]; rfl
theorem mulL_assoc (x y z : ClassSpace X R) : mulL X R (mulL X R x y) z = mulL X R x (mulL X R y z) := by rw [mulL, act_act]
theorem one_mulL (x : ClassSpace X R) : mulL X R 1 x = x := by rw [mulL, one_cap, map_sites_right]

instance instCommRing : CommRing (ClassSpace X R) where
  __ : AddCommGroup (ClassSpace X R) := inferInstance
  __ : One (ClassSpace X R) := inferInstance
  mul x y := mulL X R x y
  mul_assoc := mulL_assoc
  mul_comm := mulL_comm
  one_mul := one_mulL
  mul_one x := (mulL_comm x 1).trans (one_mulL x)
  left_distrib x := (mulL X R x).map_add
  right_distrib := (mulL X R).map_add₂
  zero_mul := (mulL X R).map_zero₂
  mul_zero x := (mulL X R x).map_zero

@[simp] theorem mulL_apply (x y : ClassSpace X R) : mulL X R x y = x * y := rfl

instance : Algebra ℝ (ClassSpace X R) := .ofModule (mulL X R).map_smul₂ fun c x => (mulL X R x).map_smul c

instance instIsTopologicalRing : IsTopologicalRing (ClassSpace X R) where continuous_mul := (mulL X R).continuous₂

theorem act_id (x y : ClassSpace X R) : act (.id X) x y = x * y := by rw [← mulL_apply, mulL]

theorem mul_def (x y : ClassSpace X R) : x * y = pull ((Map.id X).pair (.id X)) (x ⊠ y) := (act_id x y).symm

variable (X) in
theorem exists_norm_mul_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (x y : ClassSpace X R), ‖x * y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let ⟨C, C0, h⟩ := exists_norm_cap_le (.id X); ⟨C, C0, fun R _ _ x y => act_id x y ▸ h R R R _ x y⟩

variable (X) in
theorem eventually_mul_cl : ∀ᶠ d in atTop, ∀ (R : Type) [OpField R] [Algebra k R] (E F : X.Rep R), E.Syzygy d → F.IsSheaf →
    ((Pairing.sites k R).product E F).IsSheaf ∧ E.cl * F.cl = ((Pairing.sites k R).product E F).cl := by
  filter_upwards [eventually_cap_cl (.id X)] with d h R _ _ E F s t
  have l := (Pairing.sites k R).product_congr (Pairing.like_pull_self E) (.refl F)
  exact (h R R R _ E F s t).imp l.isSheaf fun e => (act_id ..).symm.trans (e.trans l.cl)

theorem twist_mul (g : X.G) (x y : ClassSpace X R) : twist g x * y = twist g (x * y) := by rw [← act_id, ← act_id, twist_cap]; rfl
theorem mul_twist (g : X.G) (x y : ClassSpace X R) : x * twist g y = twist g (x * y) := by rw [← act_id, ← act_id, cap_twist]
theorem twist_eq_mul (g : X.G) (x : ClassSpace X R) : twist g x = twist g 1 * x := by rw [twist_mul, one_mul]
@[simp] protected theorem map_mul (φ : R →ₒ[k] S) (x y : ClassSpace X R) : map φ.alg (x * y) = map φ.alg x * map φ.alg y := by
  rw [mul_def, mul_def, map_pull, map_cross]

variable (X) in
def mapHom (φ : R →ₒ[k] S) : ClassSpace X R →ₐ[ℝ] ClassSpace X S := .ofLinearMap (map φ.alg : ClassSpace X R →L[ℝ] ClassSpace X S).toLinearMap (by simp) (ClassSpace.map_mul φ)

@[simp] theorem mapHom_apply (φ : R →ₒ[k] S) (x : ClassSpace X R) : mapHom X φ x = map φ.alg x := rfl

theorem change_mul {K R' : Type} [Field K] [OpField R'] [Algebra K R'] {X' : Variety K} [X'.Projective] [X'.IsSmooth] {f : Map X' X} {φ : R →ₒ R'}
    (c : f.Changes φ.toRingHom) (x y : ClassSpace X R) : change f φ.toRingHom (x * y) = change f φ.toRingHom x * change f φ.toRingHom y := by
  have ⟨_, h, e⟩ := c
  have d := (h.prod h).changes φ.toRingHom e
  have assoc (p : Map (X.prod X) X) (q : Map X' (X'.prod X')) : p.comp ((h.prodMap h).comp q) = (p.comp (h.prodMap h)).comp q := rfl
  rw [mul_def, mul_def, ← change_cross c c d (h.fst_prodMap h) (h.snd_prodMap h)]
  refine change_pull d c _ _ (Map.prod_ext ?_ ?_) _
  · rw [assoc, h.fst_prodMap]
    exact (congrArg (·.comp f) (Map.fst_pair (.id X) (.id X))).trans (congrArg f.comp (Map.fst_pair (.id X') (.id X'))).symm
  · rw [assoc, h.snd_prodMap]
    exact (congrArg (·.comp f) (Map.snd_pair (.id X) (.id X))).trans (congrArg f.comp (Map.snd_pair (.id X') (.id X'))).symm

@[simp] theorem one_act (y : ClassSpace Y R) : act f 1 y = y := by rw [one_cap, map_sites_right]
@[simp] theorem act_one (x : ClassSpace X R) : act f x 1 = pull f x := by rw [cap_one, map_sites_left]
theorem mul_act (x x' : ClassSpace X R) (y : ClassSpace Y R) : act f (x * x') y = act f x (act f x' y) := by rw [← act_id, act_act]
@[simp] theorem map_act (φ : R →ₒ[k] S) (x : ClassSpace X R) (y : ClassSpace Y R) : map φ.alg (act f x y) = act f (map φ.alg x) (map φ.alg y) := by
  rw [cap_def, cap_def, map_pull, map_cross]
theorem push_act (x : ClassSpace X R) (y : ClassSpace Y R) : push f (act f x y) = x * push f y := (push_cap _ (.id X) f x y).trans (act_id ..)

theorem push_pull_eq_mul (x : ClassSpace X R) : push f (pull f x) = x * push f 1 := by rw [← push_act, act_one]

variable [Y.IsSmooth]

theorem act_eq_mul (x : ClassSpace X R) (y : ClassSpace Y R) : act f x y = pull f x * y := (cap_pull _ (.id Y) f x y).symm.trans (act_id ..)
@[simp] theorem pull_mul (x y : ClassSpace X R) : pull f (x * y) = pull f x * pull f y := by
  rw [← act_id, pull_cap]; exact act_eq_mul f ..

theorem push_pull_mul (x : ClassSpace X R) (y : ClassSpace Y R) : push f (pull f x * y) = x * push f y := by rw [← act_eq_mul, push_act]

theorem cross_eq_mul (x : ClassSpace X R) (y : ClassSpace Y R) : x ⊠ y = pull (X.fst Y) x * pull (X.snd Y) y := by
  simp [mul_def, ← pull_box, Map.prodMap]

variable (R) in
def pullHom : ClassSpace X R →ₐ[ℝ] ClassSpace Y R := .ofLinearMap (pull f : ClassSpace X R →L[ℝ] ClassSpace Y R).toLinearMap (pull_one f) (pull_mul f)

@[simp] theorem pullHom_apply (x : ClassSpace X R) : pullHom R f x = pull f x := rfl

end GaussianCohomology.ClassSpace
