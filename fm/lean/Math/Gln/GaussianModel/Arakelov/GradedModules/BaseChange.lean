import Gln.GaussianModel.Arakelov.GradedModules.CentralForms

noncomputable section
namespace Arakelov.Graded
open Finset Function TensorProduct
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} {a b : G} {f : A} (R : Type) [Ring R]

theorem flat_of_rat (φ : ℚ →+* R) : Module.Flat ℤ R :=
  let _ := Module.compHom R φ
  have := IsAddTorsionFree.of_module_rat R
  inferInstance

variable (𝒜) in
abbrev tensorIncl (a : G) : 𝒜.deg a ⊗[ℤ] R →ₗ[ℤ] A ⊗[ℤ] R := (𝒜.deg a).subtype.toIntLinearMap.rTensor R

variable (𝒜) in
def tensor : Graded G (A ⊗[ℤ] R) where
  deg a := (𝒜.tensorIncl R a).toAddMonoidHom.range
  one_mem := ⟨⟨1, 𝒜.one_mem⟩ ⊗ₜ 1, rfl⟩
  mul_mem' := by
    rintro a b _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    induction f with
    | add _ _ h k => rw [map_add, add_mul]; exact add_mem h k
    | tmul f s => induction g with
      | add _ _ h k => rw [map_add, mul_add]; exact add_mem h k
      | tmul g t => exact ⟨⟨_, 𝒜.mul_mem' f.2 g.2⟩ ⊗ₜ (s * t), (Algebra.TensorProduct.tmul_mul_tmul ..).symm⟩

variable {R} in
theorem tmul_mem (h : f ∈ 𝒜.deg a) (t : R) : f ⊗ₜ t ∈ (𝒜.tensor R).deg a := ⟨⟨f, h⟩ ⊗ₜ t, rfl⟩

variable {R} in
@[elab_as_elim] theorem tensor_induction {p : ∀ z ∈ (𝒜.tensor R).deg a, Prop} (tmul : ∀ f h t, p (f ⊗ₜ t) (tmul_mem h t))
    (add : ∀ y z h k, p y h → p z k → p _ (add_mem h k)) {z} (h) : p z h := by
  obtain ⟨z, rfl⟩ := h
  induction z with
  | add _ _ h k => simpa using add _ _ _ _ h k
  | tmul f t => exact tmul f f.2 t

variable (𝒜) in
@[simps] def toTensor : 𝒜.Map (𝒜.tensor R) := ⟨Algebra.TensorProduct.includeLeftRingHom, .id G, (tmul_mem · 1)⟩

@[simps] def Central.tensor (s : 𝒜.Central) : (𝒜.tensor R).Central := ⟨_, _, tmul_mem s.mem 1, fun z =>
  z.inductionOn (fun f t => (s.comm f).tmul (.one_left t)) fun _ _ => .add_right⟩

abbrev Axes.tensor (x : 𝒜.Axes r) : (𝒜.tensor R).Axes r :=
  ⟨x.cone, x.unit, x.unit_mem, (x.form · ⊗ₜ 1), fun j => tmul_mem (x.mem j) 1, fun j => ((x.axis j).tensor R).comm⟩

variable {R}

def Axes.room (x : 𝒜.Axes r) (p q : R →+* R) (h : ∀ s t, Commute (p s) (q t)) : (x.tensor R).Room R where
  const := Algebra.TensorProduct.includeRight.toRingHom.comp p
  const_mem _ := tmul_mem 𝒜.one_mem _
  copy := (Algebra.TensorProduct.map (.id ℤ A) q.toIntAlgHom).toRingHom
  copy_mem k := tensor_induction (fun _ m _ => tmul_mem m _) (fun _ _ _ _ a b => by rw [map_add]; exact AddSubgroup.add_mem _ a b) k
  copy_form _ := by simp
  commute s z := by
    induction z with
    | add _ _ a b => rw [map_add]; exact a.add_right b
    | tmul f t => exact (Commute.one_left f).tmul (h s t)

variable [Module.Flat ℤ R]

variable (𝒜 R) in
def tensorEquiv (a : G) : 𝒜.deg a ⊗[ℤ] R ≃+ (𝒜.tensor R).deg a :=
  AddMonoidHom.ofInjective (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)

theorem tensorEquiv_tmul (f : 𝒜.deg a) (t) : 𝒜.tensorEquiv R a (f ⊗ₜ t) = ⟨_, tmul_mem f.2 t⟩ := rfl

theorem self_koszul (x : 𝒜.Axes r) (m V) : (𝒜.self.koszul x.form (x.from a) m V).1 = ∑ j ∈ V, RamanujanBound.Koszul.sign j V • ((m (V.erase j)).1 * x.form j) := by
  rw [Mod.koszul_apply, AddSubmonoidClass.coe_finsetSum]
  exact sum_congr rfl fun j k => by
    have : x.form j ∈ 𝒜.deg (x.from a V - x.from a (V.erase j)) := x.maps j (by simp only [Axes.from, ← card_erase_add_one k]; module)
    simp only [this, ↓reduceDIte]; rfl

theorem Axes.IsRegular.tensor {x : 𝒜.Axes r} (h : x.IsRegular) : (x.tensor R).IsRegular := fun a m => by
  let e := (piLeft ℤ R (𝒜.deg <| x.from a ·)).toAddEquiv.trans (.piCongrRight fun _ => 𝒜.tensorEquiv R _)
  let d := 𝒜.self.koszul x.form (x.from a)
  have c (z) : (𝒜.tensor R).self.koszul (x.tensor R).form (x.from a) (e z) = e (d.rTensor R z) := by
    induction z with
    | add _ _ p q => simp only [map_add, p, q]
    | tmul f t =>
      have this (g : ∀ V, 𝒜.deg (x.from a V)) (V) : (e (g ⊗ₜ t) V).1 = (g V).1 ⊗ₜ t := by simp [e, tensorEquiv_tmul]
      exact funext fun V => Subtype.ext ((self_koszul (x.tensor R) ..).trans (by simp [-zsmul_eq_mul, this, d, self_koszul, sum_tmul, smul_tmul']))
  have := Module.Flat.rTensor_exact R (f := d) (g := d) fun _ => ⟨(h a m ·), fun ⟨_, e⟩ => e ▸ Mod.koszul_sq ..⟩
  refine e.surjective.forall.2 fun z k => ?_
  obtain ⟨y, rfl⟩ := (this z).1 (e.map_eq_zero_iff.1 ((c z).symm.trans k))
  exact ⟨_, c y⟩

namespace Mod
variable (T : 𝒜.Mod Λ)

variable (R) in
structure Ops where
  app (a : G) : Rᵐᵒᵖ →+* Module.End Λ (T a)
  comm (a b : G) (f : A) (t m) : app b t (T.act a b f m) = T.act a b f (app a t m)

variable {T} (o : T.Ops R)

def Ops.pair (a b : G) : 𝒜.deg (b - a) →+ R →+ T a →ₗ[Λ] T b :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun t => T.act a b f ∘ₗ o.app a (.op t)) fun _ _ => by rw [MulOpposite.op_add, map_add, LinearMap.comp_add])
    fun f g => AddMonoidHom.ext fun _ => LinearMap.ext fun _ => T.act_add f.2 g.2 _

def Ops.lift (a b : G) : (𝒜.tensor R).deg (b - a) →+ T a →ₗ[Λ] T b :=
  (liftAddHom (R := ℤ) (o.pair a b) fun _ _ _ => by simp only [map_zsmul]; rfl).comp (𝒜.tensorEquiv R _).symm.toAddMonoidHom

theorem Ops.lift_tmul (h : f ∈ 𝒜.deg (b - a)) (t k m) : o.lift a b ⟨f ⊗ₜ t, k⟩ m = T.act a b f (o.app a (.op t) m) := by
  rw [← tensorEquiv_tmul ⟨f, h⟩]; simp [lift, pair]

theorem Ops.lift_add (y z h k m) : o.lift a b ⟨y + z, add_mem h k⟩ m = o.lift a b ⟨y, h⟩ m + o.lift a b ⟨z, k⟩ m :=
  LinearMap.congr_fun ((o.lift a b).map_add ⟨y, h⟩ ⟨z, k⟩) m

theorem Ops.lift_mul (a b c y z h k l m) : o.lift b c ⟨z, k⟩ (o.lift a b ⟨y, h⟩ m) = o.lift a c ⟨y * z, l⟩ m := by
  induction h using tensor_induction with
  | add _ _ p q u v => rw [o.lift_add _ _ p q, map_add, u (mul_mem p k), v (mul_mem q k), ← o.lift_add]; simp only [add_mul]
  | tmul f h s => induction k using tensor_induction with
    | add _ _ p q u v => rw [o.lift_add _ _ p q, u (mul_mem (tmul_mem h s) p), v (mul_mem (tmul_mem h s) q), ← o.lift_add]; simp only [mul_add]
    | tmul g k t => simp [o.lift_tmul, h, k, mul_mem (c := c - a) h k, o.comm, T.act_act h k]

abbrev Ops.mod : (𝒜.tensor R).Mod Λ :=
  of T (fun a b z h => o.lift a b ⟨z, h⟩) (fun _ _ _ => (o.lift_tmul (cast 𝒜.one_mem) ..).trans (by simp)) (fun _ _ => o.lift_add) o.lift_mul

theorem Ops.act_tmul (h : f ∈ 𝒜.deg (b - a)) (t m) : o.mod.act a b (f ⊗ₜ t) m = T.act a b f (o.app a (.op t) m) := by simp [tmul_mem h, o.lift_tmul h]

theorem Ops.koszul_eq (x : 𝒜.Axes r) : o.mod.koszul (x.form · ⊗ₜ 1) (x.from a) = T.koszul x.form (x.from a) := by
  refine LinearMap.ext fun m => funext fun V => ?_
  rw [koszul_apply, T.koszul_apply]
  exact sum_congr rfl fun j k => by rw [o.act_tmul (x.maps j (by simp only [Axes.from, ← card_erase_add_one k]; module))]; simp

theorem Ops.koszulDefect_tensor (μ) (x : 𝒜.Axes r) : o.mod.koszulDefect μ (x.tensor R) a = T.koszulDefect μ x a := congrArg (fun d => μ (LinearMap.ker d) d.range) (o.koszul_eq x)

theorem Ops.regular_iff {x : 𝒜.Axes r} {W} : o.mod.Regular (x.tensor R) W ↔ T.Regular x W := by simp only [Mod.regular_iff, koszulDefect_tensor]

@[simps! app] def Hom.ofTensor {S T : (𝒜.tensor R).Mod Λ} (φ : ∀ a, S a →ₗ[Λ] T a)
    (h : ∀ a b, ∀ f ∈ 𝒜.deg (b - a), ∀ t m, φ b (S.act a b (f ⊗ₜ t) m) = T.act a b (f ⊗ₜ t) (φ a m)) : S.Hom T :=
  .of φ fun a b _ k m => tensor_induction (h a b · · · m) (fun _ _ p q u v => by rw [act_add _ p q, act_add _ p q, map_add, u, v]) k

end Mod
end Arakelov.Graded
