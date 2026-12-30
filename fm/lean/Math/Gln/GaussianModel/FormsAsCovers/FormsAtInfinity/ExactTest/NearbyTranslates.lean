import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.LocalDerivativeBounds

namespace FormsAsCovers.Infinity.Exact
open Filter Topology Matrix

variable {n : ℕ}

theorem eventually_translates {K O : Set (Matrix (Fin n) (Fin n) ℂ)} (c : IsCompact K) (o : IsOpen O) (s : K ⊆ O) {g : Matrix (Fin n) (Fin n) ℂ}
    (u : IsUnit g.det) : ∀ᶠ h in 𝓝 g, ∀ γ, h * γ ∈ K → g * γ ∈ O := by
  have i : ContinuousAt Inv.inv g := continuousAt_matrix_inv g (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ u.ne_zero)
  have a : ∀ᶠ h in 𝓝 g, h.det ≠ 0 := (continuous_id.matrix_det.continuousAt (x := g)).eventually_ne u.ne_zero
  have b : ∀ᶠ h in 𝓝 g, ∀ b ∈ K, g * h⁻¹ * b ∈ O := c.eventually_forall_of_forall_eventually fun b m => by
    have k : ContinuousAt (fun z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ => g * z.1⁻¹ * z.2) (g, b) := by
      generalize (Inv.inv : Matrix (Fin n) (Fin n) ℂ → _) = f at i ⊢
      exact (continuousAt_const.mul i.fst').mul continuousAt_snd
    exact k.eventually_mem (o.mem_nhds (by simp only [mul_nonsing_inv g u, one_mul]; exact s m))
  filter_upwards [a, b] with h a b γ m
  have := b _ m
  rwa [mul_assoc, nonsing_inv_mul_cancel_left h γ a.isUnit] at this

theorem entry_sub (A : Matrix (Fin n) (Fin n) ℂ) (i k) : (of.symm (1 + A) - of.symm 1 : Fin n → Fin n → ℂ) i k = A i k :=
  add_sub_cancel_left ((1 : Matrix (Fin n) (Fin n) ℂ) i k) (A i k)

end FormsAsCovers.Infinity.Exact
