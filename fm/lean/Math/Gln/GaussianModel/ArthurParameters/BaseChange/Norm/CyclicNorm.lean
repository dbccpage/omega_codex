import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Group

namespace ArthurParameters.Change
variable {A B Φ Ψ : Type}

def twistedNorm [Monoid A] (θ : A → A) (x : A) : ℕ → A
  | 0 => 1
  | k + 1 => x * θ (twistedNorm θ x k)

section
variable [Monoid A] [Monoid B] [FunLike Φ A A] [MonoidHomClass Φ A A] [FunLike Ψ A B] [MonoidHomClass Ψ A B] (θ : Φ)

theorem map_twistedNorm (f : Ψ) {θ θ'} (h : ∀ x, f (θ x) = θ' (f x)) (x k) : f (twistedNorm θ x k) = twistedNorm θ' (f x) k := by induction k <;> simp [twistedNorm, *]

theorem iterate_twisted (x g k) : (x * θ ·)^[k] g = twistedNorm θ x k * θ^[k] g := by
  induction k <;> simp [-Function.iterate_succ, Function.iterate_succ_apply', twistedNorm, mul_assoc, *]

theorem twistedNorm_succ₂ (x k) : twistedNorm θ x (k + 1) = twistedNorm θ x k * θ^[k] x := by
  induction k with
  | zero => simp [twistedNorm]
  | succ k ih => rw [twistedNorm, Function.iterate_succ_apply']; nth_rw 1 [ih]; rw [map_mul, twistedNorm, mul_assoc]

theorem twistedNorm_fixed {x} (e : θ x = x) (k) : twistedNorm θ x k = x ^ k := by induction k <;> simp [twistedNorm, pow_succ', *]
@[simp] theorem twistedNorm_one₂ (k) : twistedNorm θ 1 k = 1 := by rw [twistedNorm_fixed θ (map_one θ), one_pow]

theorem twistedNorm_semiconj {x k} (e : θ^[k] x = x) : x * θ (twistedNorm θ x k) = twistedNorm θ x k * x := by rw [← twistedNorm, twistedNorm_succ₂, e]

end

theorem twistedNorm_eq_prod [CommMonoid A] [FunLike Φ A A] [MonoidHomClass Φ A A] (θ : Φ) (x k) : twistedNorm θ x k = ∏ i ∈ .range k, θ^[i] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [twistedNorm_succ₂, ih, Finset.prod_range_succ]

@[simps] def normHom [CommMonoid A] [FunLike Φ A A] [MonoidHomClass Φ A A] (θ : Φ) (k : ℕ) : A →* A where
  toFun x := twistedNorm θ x k
  map_one' := twistedNorm_one₂ θ k
  map_mul' x y := by simp [twistedNorm_eq_prod, Finset.prod_mul_distrib]

section
variable [Group A] (θ : A →* A) {H : Subgroup A}

theorem twistedNorm_conj (g x k) : twistedNorm θ (g * x * (θ g)⁻¹) k = g * twistedNorm θ x k * (θ^[k] g)⁻¹ := by
  induction k with
  | zero => simp [twistedNorm]
  | succ k ih => rw [twistedNorm, ih, Function.iterate_succ_apply']; simp [twistedNorm, mul_assoc]

theorem twistedNorm_mul (d x k) : twistedNorm θ (d * x) k = twistedNorm (x * θ · * x⁻¹) d k * twistedNorm θ x k := by
  induction k with
  | zero => simp [twistedNorm]
  | succ k ih => simp only [twistedNorm, ih, map_mul]; group

theorem twistedNorm_mem {θ : A → A} (h : ∀ x ∈ H, θ x ∈ H) {x} (m : x ∈ H) : ∀ k, twistedNorm θ x k ∈ H
  | 0 => one_mem _
  | k + 1 => mul_mem m (h _ (twistedNorm_mem h m k))

theorem mem_of_coprime {x : A} {d l : ℕ} (co : d.Coprime l) (p : x ^ d ∈ H) (q : x ^ l ∈ H) : x ∈ H := by
  have := mul_mem (zpow_mem p (d.gcdA l)) (zpow_mem q (d.gcdB l))
  rwa [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, co, Nat.cast_one, zpow_one] at this

end

theorem pow_div_twistedNorm [CommGroup A] (θ : A →* A) {H : Subgroup A} (h : ∀ x ∈ H, θ x ∈ H) {x} (m : x ∈ H) (k) : x ^ k / twistedNorm θ x k ∈ H.map (.id A / θ) := by
  induction k with
  | zero => rw [twistedNorm, pow_zero, div_one]; exact one_mem _
  | succ k ih =>
    convert mul_mem ih (Subgroup.mem_map_of_mem (.id A / θ) (twistedNorm_mem h m k))
    simp [twistedNorm, pow_succ']

end ArthurParameters.Change
