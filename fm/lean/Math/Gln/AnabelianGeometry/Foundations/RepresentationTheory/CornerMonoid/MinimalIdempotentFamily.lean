import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.PeriodicPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IdempotentCornerMaps

section
variable {Sg : Type} {M : ℕ → Type} [∀ κ, Monoid (M κ)]

def IsMinimalIdempotentFamily (ph : ∀ κ, List Sg → M κ) (Sl : Set Sg) (e : ∀ κ, M κ) : Prop :=
  (∀ κ u v, ph κ (u ++ v) = ph κ v * ph κ u) ∧ FFa ph Sl e ∧ (∀ κ, e κ * e κ = e κ) ∧
  ∀ f, FFa ph Sl f → (∀ κ, f κ * f κ = f κ) → (∀ κ, e κ * f κ * e κ = f κ) → f = e

theorem wordClosure_mono (ph : ∀ κ, List Sg → M κ) {Sl Sl' : Set Sg} (h : Sl ⊆ Sl')
    (g : ∀ κ, M κ) (hg : FFa ph Sl g) : FFa ph Sl' g := by
  intro κ₀
  obtain ⟨u, hu, hS, hE⟩ := hg κ₀
  exact ⟨u, hu, fun d hd => h (hS d hd), hE⟩

@[ext]
structure CornerMonoid (ph : ∀ κ, List Sg → M κ) (Sl : Set Sg) (e : ∀ κ, M κ) where
  val : ∀ κ, M κ
  ff : FFa ph Set.univ val
  und : ∀ κ, e κ * val κ * e κ = val κ

variable {ph : ∀ κ, List Sg → M κ} {Sl : Set Sg} {e : ∀ κ, M κ}

theorem minimalIdempotent_mul_eq_of_corner (hG : IsMinimalIdempotentFamily ph Sl e) (g : ∀ κ, M κ)
    (hg : ∀ κ, e κ * g κ * e κ = g κ) (κ : ℕ) : e κ * g κ = g κ := by
  conv_lhs => rw [← hg κ]
  rw [← mul_assoc, ← mul_assoc, hG.2.2.1 κ, hg κ]

theorem mul_minimalIdempotent_eq_of_corner (hG : IsMinimalIdempotentFamily ph Sl e) (g : ∀ κ, M κ)
    (hg : ∀ κ, e κ * g κ * e κ = g κ) (κ : ℕ) : g κ * e κ = g κ := by
  conv_lhs => rw [← hg κ]
  rw [mul_assoc, hG.2.2.1 κ, hg κ]

instance cornerMonoid_monoid [hG : Fact (IsMinimalIdempotentFamily ph Sl e)] : Monoid (CornerMonoid ph Sl e) where
  mul a b := ⟨fun κ => a.val κ * b.val κ, FinitePowFactorialPeriod.FFa_mul_of_FFa ph _ hG.out.1 _ _ a.ff b.ff, fun κ => by
    rw [← mul_assoc, minimalIdempotent_mul_eq_of_corner hG.out a.val a.und, mul_assoc, mul_minimalIdempotent_eq_of_corner hG.out b.val b.und]⟩
  one := ⟨e, wordClosure_mono ph (Set.subset_univ _) e hG.out.2.1, fun κ => by
    rw [hG.out.2.2.1 κ, hG.out.2.2.1 κ]⟩
  mul_assoc a b c := CornerMonoid.ext (funext fun κ => mul_assoc _ _ _)
  one_mul a := CornerMonoid.ext (funext fun κ => minimalIdempotent_mul_eq_of_corner hG.out a.val a.und κ)
  mul_one a := CornerMonoid.ext (funext fun κ => mul_minimalIdempotent_eq_of_corner hG.out a.val a.und κ)

theorem cornerMonoid_mul_val [Fact (IsMinimalIdempotentFamily ph Sl e)] (a b : CornerMonoid ph Sl e) (κ : ℕ) :
    (a * b).val κ = a.val κ * b.val κ := rfl

theorem cornerMonoid_one_val [Fact (IsMinimalIdempotentFamily ph Sl e)] (κ : ℕ) :
    (1 : CornerMonoid ph Sl e).val κ = e κ := rfl

end

end Hzk
end G
end PadicSections
