import Gln.GaussianModel.Cohomology.Classes.Product.Main
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Main
import Gln.GaussianModel.Cohomology.Motive.ProductMaps
noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace
variable {k R S : Type} [Field k] [OpField R] [Algebra k R] [OpField S] [Algebra k S] {V W X Y Z : Variety k} [V.Projective] [V.IsSmooth]
  [W.Projective] [W.IsSmooth] [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] [Z.Projective] [Z.IsSmooth]

namespace ClassSpace
@[irreducible] def dot : ClassSpace X R →L[ℝ] ClassSpace X R →L[ℝ] ℝ := ContinuousLinearMap.compL ℝ _ _ _ chi ∘L mulL X R

scoped notation3:72 x:73 " ⬝ " y:73 => dot x y

variable (x x' : ClassSpace X R) (y y' : ClassSpace Y R) (f : Map X Y) [f.Linear]

theorem dot_def : x ⬝ x' = chi (x * x') := by simp [dot]
theorem mul_push : y * push f x = push f (pull f y * x) := (push_pull_mul ..).symm
theorem push_mul : push f x * y = push f (x * pull f y) := by rw [mul_comm, mul_push, mul_comm]
@[simp] theorem pull_pow (n : ℕ) : pull f (y ^ n) = pull f y ^ n := map_pow (pullHom R f) y n
theorem dot_comm : x ⬝ x' = x' ⬝ x := by simp [dot_def, mul_comm]
theorem mul_dot (a : ClassSpace X R) : (a * x) ⬝ x' = x ⬝ (a * x') := by simp only [dot_def]; ring_nf
theorem push_dot : push f x ⬝ y = x ⬝ pull f y := by simp [dot_def, push_mul]
theorem dot_push : y ⬝ push f x = pull f y ⬝ x := by rw [dot_comm, push_dot, dot_comm]
@[simp] theorem map_dot (φ : R →ₒ[k] S) : map φ.alg x ⬝ map φ.alg x' = x ⬝ x' := by rw [dot_def, ← ClassSpace.map_mul, chi_map, dot_def]

variable (X) in
theorem exists_abs_dot_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (x y : ClassSpace X R), |x ⬝ y| ≤ C * ‖x‖ * ‖y‖ :=
  (exists_norm_mul_le X).imp fun _ h => ⟨h.1, fun R _ _ x y => dot_def x y ▸ (abs_chi_le _).trans (h.2 R x y)⟩

@[simp] theorem pull_pair_box (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] : pull (f.pair g) (x ⊠ y) = pull f x * pull g y := by simp [cross_eq_mul]
@[simp] theorem push_fst_box : push (X.fst Y) (x ⊠ y) = chi y • x := by simp [cross_eq_mul, ← mul_push, push_fst_pull_snd]
@[simp] theorem push_snd_box : push (X.snd Y) (x ⊠ y) = chi x • y := by simp [cross_eq_mul, ← push_mul, push_snd_pull_fst]
@[simp] theorem box_mul_box : (x ⊠ y) * (x' ⊠ y') = (x * x') ⊠ (y * y') := by simp only [cross_eq_mul, pull_mul]; ring
@[simp] theorem box_dot_box : (x ⊠ y) ⬝ (x' ⊠ y') = x ⬝ x' * y ⬝ y' := by simp [dot_def]
end ClassSpace

namespace Motive
theorem push_iso (f : Map X Y) [f.Linear] (g : Map W X) (g' : Map X W) [g.Linear] [g'.Linear] (x : ClassSpace X R)
    (a : g.comp g' = .id _ := by simp) (b : g'.comp g = .id _ := by simp) : push f x = push (f.comp g) (pull g x) := by
  rw [← push_eq_pull b a, push_push]; simp [a]

theorem push_snd (F : ClassSpace (X.prod Y) R) : push (X.snd Y) F = push (Y.fst X) (pull ((Y.snd X).pair (Y.fst X)) F) := by
  rw [push_iso _ ((Y.snd X).pair (Y.fst X)) ((X.snd Y).pair (X.fst Y))]; simp

theorem push_fst_prod (F : ClassSpace (W.prod (Y.prod Z)) R) : push (fst ..) F =
    push (W.fst Y) (push (fst _ Z) (pull (((fst ..).comp (fst ..)).pair (((snd ..).comp (fst ..)).pair (snd ..))) F)) := by
  rw [push_push, push_iso (fst ..) (((W.fst Y).comp (fst _ Z)).pair (((snd ..).comp (fst ..)).pair (snd ..)))
    (((fst ..).pair ((fst ..).comp (snd ..))).pair ((snd ..).comp (snd ..)))]
  simp

theorem fubini (F : ClassSpace ((W.prod Y).prod Z) R) : push (W.fst Y) (push (fst _ Z) F) =
    push (W.fst Z) (push (fst _ Y) (pull ((((fst ..).comp (fst ..)).pair (snd ..)).pair ((snd ..).comp (fst ..))) F)) := by
  rw [push_push, push_push, push_iso _ ((((W.fst Z).comp (fst _ Y)).pair (snd ..)).pair ((snd ..).comp (fst ..)))
    ((((fst ..).comp (fst ..)).pair (snd ..)).pair ((snd ..).comp (fst ..)))]
  simp

theorem pull_push_of_iso (θ : Map V (X.prod Z)) (θ' : Map (X.prod Z) V) [θ.Linear] [θ'.Linear] (g : Map W X) [g.Linear] (x : ClassSpace W R)
    (a : θ'.comp θ = .id _ := by simp) (b : θ.comp θ' = .id _ := by simp) :
    pull ((fst ..).comp θ) (push g x) = push (θ'.comp (g.prodMap (.id Z))) (pull (fst ..) x) := by
  rw [← pull_pull, pull_fst_push, ← push_eq_pull a b, push_push]

end GaussianCohomology.Motive
