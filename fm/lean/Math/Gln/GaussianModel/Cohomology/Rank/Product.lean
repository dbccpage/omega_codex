import Gln.GaussianModel.Cohomology.Rank.Defs
import Gln.GaussianModel.Cohomology.Rank.Induced

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianCohomology.Pairing
open Function
variable {k R Λ N : Type} [CommRing k] [Ring R] [Ring Λ] [Ring N] [Algebra k R] [Algebra k Λ] [Algebra k N] (P : Pairing k R Λ N)
  {U U' U'' V V' V'' T : Type} [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U'] [AddCommGroup U''] [Module R U'']
  [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [AddCommGroup V''] [Module Λ V''] [AddCommGroup T] [Module N T]

variable (U) in
def action : Λᵐᵒᵖ →+* Module.End N (Induced (P.left : R →+* N) U) where
  toFun y := Induced.lift ⟨⟨fun u => P.right y.unop • Induced.of _ u, by simp⟩, by simp [smul_smul, (P.commute _ _).eq]⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_smul]

@[simp] theorem action_of (y) (u : U) : P.action U y (Induced.of _ u) = P.right y.unop • Induced.of _ u := Induced.lift_of ..

variable (U V) in
abbrev Tensor := Balanced V (P.action U)

def tmul : U →+ V →+ P.Tensor U V := .mk' (fun u => .mk' (fun v => Balanced.tmul _ v (Induced.of _ u)) (by simp)) fun _ _ => by ext; simp

theorem tmul_def (u : U) (v : V) : P.tmul u v = Balanced.tmul _ v (Induced.of _ u) := rfl
@[simp] theorem smul_tmul (x : R) (u : U) (v : V) : P.tmul (x • u) v = P.left x • P.tmul u v := by simp [tmul_def]
@[simp] theorem tmul_smul (y : Λ) (u : U) (v : V) : P.tmul u (y • v) = P.right y • P.tmul u v := by simp [tmul_def, Balanced.tmul_smul]

@[simp] theorem scalar_tmul [Module k U] [IsScalarTower k R U] (c : k) (u : U) (v : V) : P.tmul (c • u) v = c • P.tmul u v := by
  rw [← algebraMap_smul R, smul_tmul]; simp

@[simp] theorem tmul_scalar [Module k V] [IsScalarTower k Λ V] (c : k) (u : U) (v : V) : P.tmul u (c • v) = c • P.tmul u v := by
  rw [← algebraMap_smul Λ, tmul_smul]; simp

structure IsBilinear (f : U → V → T) : Prop where
  add_left (u u' v) : f (u + u') v = f u v + f u' v := by simp
  add_right (u v v') : f u (v + v') = f u v + f u v' := by simp
  smul_left (x : R) (u v) : f (x • u) v = P.left x • f u v := by simp
  smul_right (y : Λ) (u v) : f u (y • v) = P.right y • f u v := by simp

variable {P}

@[elab_as_elim] theorem Tensor.induction {p : P.Tensor U V → Prop} (z) (tmul : ∀ (n : N) u v, p (n • P.tmul u v)) (add : ∀ y z, p y → p z → p (y + z)) : p z :=
  Balanced.induction (fun v b => (isInduced_of (P.left : R →+* N) U).induction b (fun n u => by rw [map_smul]; exact tmul n u v)
    fun _ _ => by rw [map_add]; exact add _ _) add z

@[ext high] theorem hom_ext {f g : P.Tensor U V →ₗ[N] T} (h : ∀ u v, f (P.tmul u v) = g (P.tmul u v)) : f = g :=
  LinearMap.ext fun z => Tensor.induction z (by simp [h]) (by simp +contextual)

variable (P)

def lift (f : U → V → T) (h : P.IsBilinear f) : P.Tensor U V →ₗ[N] T :=
  Balanced.lift _ (fun v => Induced.lift ⟨⟨(f · v), (h.add_left · · v)⟩, (h.smul_left · · v)⟩)
    (fun _ _ b => (isInduced_of (P.left : R →+* N) U).induction b (by simp [h.add_right]) (by simp +contextual [add_add_add_comm]))
    fun _ _ b => (isInduced_of (P.left : R →+* N) U).induction b (by simp [h.smul_right]) (by simp +contextual)

@[simp] theorem lift_tmul (f : U → V → T) (h u v) : P.lift f h (P.tmul u v) = f u v := by simp [lift, tmul_def]

def tensorMap₂ (f : U →ₗ[R] U') (g : V →ₗ[Λ] V') : P.Tensor U V →ₗ[N] P.Tensor U' V' := P.lift (fun u v => P.tmul (f u) (g v)) {}

@[simp] theorem tensorMap_tmul_pairing (f : U →ₗ[R] U') (g : V →ₗ[Λ] V') (u v) : P.tensorMap₂ f g (P.tmul u v) = P.tmul (f u) (g v) := lift_tmul ..

variable (U V) in
def swap : P.Tensor U V ≃ₗ[N] P.symm.Tensor V U :=
  .ofLinearMap (P.lift (fun u v => P.symm.tmul v u) {}) (P.symm.lift (fun v u => P.tmul u v) {}) (by ext; simp) (by ext; simp)

@[simp] theorem swap_tmul (u : U) (v : V) : P.swap U V (P.tmul u v) = P.symm.tmul v u := by simp [swap]

theorem tensorMap_id_left (g : V →ₗ[Λ] V') : P.tensorMap₂ (.id : U →ₗ[R] U) g = Balanced.map _ g := by ext; rw [tensorMap_tmul_pairing]; simp [tmul_def]

theorem tensorMap_comp_swap (f : U →ₗ[R] U') (g : V →ₗ[Λ] V') :
    P.symm.tensorMap₂ g f ∘ₗ (P.swap U V).toLinearMap = (P.swap U' V').toLinearMap ∘ₗ P.tensorMap₂ f g := by ext; simp

variable (U) in
theorem exact_right [RegularRing Λ] {f : V →ₗ[Λ] V'} {g : V' →ₗ[Λ] V''} (e : Exact f g) : Exact (P.tensorMap₂ (.id : U →ₗ[R] U) f) (P.tensorMap₂ .id g) := by
  simpa only [tensorMap_id_left] using Balanced.map_exact _ e

variable (V) in
theorem exact_left [RegularRing R] {f : U →ₗ[R] U'} {g : U' →ₗ[R] U''} (e : Exact f g) : Exact (P.tensorMap₂ f (.id : V →ₗ[Λ] V)) (P.tensorMap₂ g .id) :=
  (Exact.iff_of_ladder_linearEquiv (P.tensorMap_comp_swap f .id) (P.tensorMap_comp_swap g .id)).1 (P.symm.exact_right V e)

theorem tensorMap_eq (f : U →ₗ[R] U') (g : V →ₗ[Λ] V') :
    P.tensorMap₂ f g = Balanced.map _ g ∘ₗ (P.swap U' V).symm.toLinearMap ∘ₗ Balanced.map _ f ∘ₗ (P.swap U V).toLinearMap := by
  rw [← tensorMap_id_left, ← tensorMap_id_left, tensorMap_comp_swap]; ext; simp [-swap_tmul]

theorem tensorMap_surjective {f : U →ₗ[R] U'} {g : V →ₗ[Λ] V'} (a : Surjective f) (b : Surjective g) : Surjective (P.tensorMap₂ f g) := P.tensorMap_eq f g ▸
  (Balanced.map_surjective _ b).comp ((P.swap U' V).symm.surjective.comp ((Balanced.map_surjective _ a).comp (P.swap U V).surjective))

theorem tensorMap_injective [RegularRing R] [RegularRing Λ] {f : U →ₗ[R] U'} {g : V →ₗ[Λ] V'} (a : Injective f) (b : Injective g) : Injective (P.tensorMap₂ f g) :=
  P.tensorMap_eq f g ▸ (Balanced.map_injective _ b).comp ((P.swap U' V).symm.injective.comp ((Balanced.map_injective _ a).comp (P.swap U V).injective))

variable (U V) [Module k U] [IsScalarTower k R U] [Module k V] [IsScalarTower k Λ V]

def ends : Pairing k (Module.End R U) (Module.End Λ V) (Module.End N (P.Tensor U V)) where
  left := .ofLinearMap ⟨⟨(P.tensorMap₂ · .id), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ (by ext; simp) fun _ _ => by ext; simp
  right := .ofLinearMap ⟨⟨P.tensorMap₂ .id, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ (by ext; simp) fun _ _ => by ext; simp
  commute _ _ := hom_ext (by simp)

@[simp] theorem ends_left (f) : (P.ends U V).left f = P.tensorMap₂ f .id := rfl
@[simp] theorem ends_right (g) : (P.ends U V).right g = P.tensorMap₂ .id g := rfl

end GaussianCohomology.Pairing
