import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.PadicLimit
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_eq_mul_of_toZMod_eq_zero (y : ℤ_[p]) (h : PadicInt.toZMod y = 0) : ∃ y', y = p * y' := by
  have h1 : y ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
  exact h1

theorem padicInt_natCast_prime_ne_zero : (p : ℤ_[p]) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem eq_zero_of_saturated_of_toZMod_eq_zero {ι : Type} (K : (ι → ℤ_[p]) → Prop) (hdiv : ∀ y, K (fun i => (p : ℤ_[p]) * y i) → K y)
    (s' : ι) (hmod : ∀ y, K y → y s' = 0 → ∀ i, PadicInt.toZMod (y i) = 0) :
    ∀ y, K y → y s' = 0 → ∀ i, y i = 0 := by
  have key : ∀ n : ℕ, ∀ y, K y → y s' = 0 → ∀ i, ‖y i‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro y _ _ i; simpa using PadicInt.norm_le_one (y i)
    | succ n ih =>
      intro y hy h0 i
      choose y' hy' using fun j => exists_eq_mul_of_toZMod_eq_zero p (y j) (hmod y hy h0 j)
      have e : y = fun j => (p : ℤ_[p]) * y' j := funext hy'
      have hK : K y' := hdiv y' (e ▸ hy)
      have h0' : y' s' = 0 := by
        have := hy' s'
        rw [h0] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (padicInt_natCast_prime_ne_zero p)
      have h1 := ih y' hK h0' i
      rw [hy' i, norm_mul, PadicInt.norm_p]
      have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have e2 : (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (p : ℝ)⁻¹ * (p : ℝ) ^ (-(n : ℤ)) := by
        push_cast
        rw [neg_add, zpow_add₀ hp.ne', zpow_neg_one, mul_comm]
      rw [e2]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
  intro y hy h0 i
  have h1 : ‖y i‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_zpow_neg_of_strictMono p id strictMono_id) (fun n => key _ y hy h0 i)
  exact norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _))
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
