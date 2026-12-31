import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Primes

namespace FiniteCoverTheory.DivisibilityMarkings
variable {I : Index} {X : Type*} [Plots I X]

theorem Family.mean_linear (s : Family X) : (∀ a, (s.mean fun _ => a) = a) ∧
    (∀ f g : X → I.K, Internal f → Internal g → (s.mean fun x => f x + g x) = s.mean f + s.mean g ∧
      (s.mean fun x => f x - g x) = s.mean f - s.mean g) ∧
    (∀ (f : X → I.K) a, Internal f → (s.mean fun x => a * f x) = a * s.mean f ∧
      (s.mean fun x => f x * a) = s.mean f * a ∧ (s.mean fun x => f x / a) = s.mean f / a) ∧
    ∀ f : X → I.K, Internal f → (s.mean fun x => -f x) = -s.mean f :=
  ⟨s.mean_const, fun _ _ _ _ => ⟨s.mean_add, s.mean_sub⟩, fun _ a _ => ⟨s.mean_const_mul a, s.mean_mul_const a, s.mean_div a⟩,
    fun _ _ => s.mean_neg⟩

theorem Index.N.sum_linear (n : I.N) : (∀ a, (n.sum fun _ => a) = n.val * a) ∧
    (∀ f g : I.N → I.K, Internal f → Internal g → (n.sum fun x => f x + g x) = n.sum f + n.sum g ∧
      (n.sum fun x => f x - g x) = n.sum f - n.sum g) ∧
    (∀ (f : I.N → I.K) a, Internal f → (n.sum fun x => a * f x) = a * n.sum f ∧
      (n.sum fun x => f x * a) = n.sum f * a ∧ (n.sum fun x => f x / a) = n.sum f / a) ∧
    ∀ f : I.N → I.K, Internal f → (n.sum fun x => -f x) = -n.sum f :=
  ⟨n.sum_const, fun _ _ _ _ => ⟨n.sum_add, n.sum_sub⟩,
    fun _ a h => ⟨n.sum_const_mul a, n.sum_mul_const a, by simpa only [div_eq_mul_inv] using n.sum_mul_const a⁻¹ h⟩,
    fun _ _ => n.sum_neg⟩

end FiniteCoverTheory.DivisibilityMarkings
