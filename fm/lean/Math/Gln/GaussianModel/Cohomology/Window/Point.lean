import Gln.GaussianModel.Cohomology.Window.ExternalProduct
import Gln.GaussianModel.Cohomology.Classes.Product.Main
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Point
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary
import Gln.GaussianModel.Cohomology.Rank.GenericOperator

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct ClassSpace

abbrev _root_.GaussianCohomology.Test.none (B : Type) [Ring B] : Test B := ⟨Empty, 0, by simp, nofun, fun _ => rfl⟩

theorem _root_.GaussianCohomology.Test.regular_none {k Λ B : Type} [CommRing k] [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] (V : WindowAlgebraModule k Λ B) : (Test.none B).Regular V :=
  fun _ _ => ⟨0, Subsingleton.elim ..⟩

namespace Scalars
scoped instance (priority := 10) (k : Type) [Field k] : Norm k := Neumann.trivialNorm k
scoped instance (k : Type) [Field k] : Neumann k := Neumann.of_divisionRing k
end Scalars

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {B R S N : Type} [Ring B] [Algebra k B] [Ring R] [Algebra k R] [Norm R] [Neumann R]
  [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring N] [Algebra k N] [Norm N] [Neumann N] {W : Window X B} {ρ : B →ₐ[k] S} {t : S}

open Scalars in
theorem cap_push_one [X.IsSmooth] (f : Map Y X) [f.Linear] (z : ClassSpace X S) : cap (Pairing.unit k S).symm (.id X) (push f 1) z = push f (pull f z) := by
  rw [cap_comm, ← push_cap, cap_one]
  exact congrArg (fun z => push f (pull f z)) (ClassSpace.map_id z)

variable (k) in
abbrev unitMat : FormMatrixWithCoefficients (point k) k := ⟨Unit, Unit, 0, 0, fun _ _ => Unit, fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ => (point k).one_mem⟩

variable (k) in
def pt : Window (point k) k where
  test := .none k
  terms := Unit
  weight := 1
  twist := 0
  kernel _ := unitMat k
  isKernel _ := by
    let β : Bases (point k) := ⟨fun _ => Unit, fun _ _ => 1, fun _ _ => LinearMap.id (R := k) (M := k), fun _ _ => (point k).one_mem, fun _ _ => rfl, by simp,
      fun {_} (a : k) _ => (Fintype.sum_unique _).trans (mul_one a)⟩
    refine ⟨β, 0, polarises_point k _, fun _ => zero_mem _, fun g => .of_forall fun n => ⟨⟨Empty, inferInstance, 0, fun _ _ _ V _ v => ?_, Empty, inferInstance, 0,
      fun _ _ _ V _ v => by simp [eq_iff_true_of_subsingleton]⟩, fun _ _ _ _ _ => good_point ..⟩⟩
    have e (i j) : (unitMat k).part β (g + n • 0) i j = 1 := show ∑ _ : Unit, (1 * 1 * 1 : k) = 1 by simp
    have : V.mat ((unitMat k).part β (g + n • 0)) v = v := funext fun j => by
      rw [V.mat_apply, Fintype.sum_eq_single j fun i h => (h (by obtain ⟨⟨⟩, ⟨⟩⟩ := i; obtain ⟨⟨⟩, ⟨⟩⟩ := j; rfl)).elim, e, V.act_one]
    rw [this, V.mat_zero]
    exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

omit [Norm S] [Neumann S] in
theorem regular_pt (ρ : k →ₐ[k] S) (t : S) : (pt k).Regular ρ t := ⟨fun c => (ρ.commutes c ▸ Algebra.commutes c t).symm, Test.regular_none _⟩

theorem clMod_pt (V : WindowAlgebraModule k S k) [Module.Finite S V] [Module.Projective S V] : (pt k).clMod V = rdim S V • 1 := by
  refine (Fintype.sum_unique (ι := Unit) _).trans ((one_smul ..).trans ((ClassSpace.twist_zero _).trans (.trans (Rep.Like.cl ?_) (cl_times (M := (point k).O) .of_finite V))))
  refine Rep.like_of_bijective (E := (unitMat k).rep V) ⟨⟨.proj () ∘ₗ Submodule.subtype _, fun h => (FormMatrixWithCoefficients.mem_free V).1 h ()⟩, fun _ _ => rfl⟩
    ⟨fun _ _ e => Subtype.ext (funext fun _ => e), fun x => x.inductionOn (fun a v => ⟨(a : (point k).A) • (unitMat k).elt V () v, ?_⟩) fun _ _ => (LinearMap.range _).add_mem⟩
  change (a : (point k).A) • (unitMat k).gen V () v () = _
  exact (congrArg _ ((FormMatrixWithCoefficients.gen_apply ..).trans (Fintype.sum_unique (ι := Unit) _))).trans (congrArg₂ (TensorProduct.tmul k) (mul_one (a : (point k).A)) (V.act_one v))

theorem cl_pt (ρ : k →ₐ[k] S) (t : S) : (pt k).cl ρ t = ‖t‖ • 1 := by rw [cl_def _ (regular_pt ρ t).1, clMod_pt, realDim_span_singleton]

theorem Regular.scale (h : W.Regular ρ t) (P : Pairing k R S N) (e : R) :
    W.Regular (P.right.comp ρ) (P.left e * P.right t) ∧ W.cl (P.right.comp ρ) (P.left e * P.right t) = ‖e‖ • ClassSpace.map P.right (W.cl ρ t) := by
  rw [(P.commute ..).eq]
  have r : W.Regular (P.right.comp ρ) (P.right t * P.left e) := h.mul_right P.symm e
  let _ := Neumann.trivialNorm k
  have := Neumann.of_divisionRing k
  have a := (h.box (regular_pt (Algebra.ofId k R) e) P.symm).2
  have b := (r.box (regular_pt (.id k k) 1) (.unit k N)).2
  have q := (b.symm.trans (by congr 1 <;> [ext; skip] <;> simp)).trans a
  rw [cl_pt, cl_pt, map_smul, map_smul, box_one, box_one, Neumann.one, one_smul] at q
  exact ⟨r, by simpa using congrArg (pull ((Map.id X).pair X.toPoint)) q⟩

end GaussianCohomology.Window
