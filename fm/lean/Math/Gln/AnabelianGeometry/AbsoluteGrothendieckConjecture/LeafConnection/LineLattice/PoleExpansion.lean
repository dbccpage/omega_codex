import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC]

structure nn_T (O : Subring (PS 0 CC)) (w : Fin 1 → ℤ) (τ : PS 0 CC →ₗ[CC] PS 0 CC) : Prop where
  w0 : w 0 = 1
  X_mem : X 0 ∈ O
  Euler_mem₂ : ∀ f ∈ O, WeightedEulerOperator w f ∈ O
  mul : ∀ f ∈ O, ∀ g ∈ O, τ (f * g) = τ f * τ g
  tX : ∀ b : ℕ, τ (X 0 ^ b) = X 0 ^ b
  tEu : ∀ f ∈ O, WeightedEulerOperator w (τ f) = τ (WeightedEulerOperator w f)

def nn_rel (O : Subring (PS 0 CC)) (τ : PS 0 CC →ₗ[CC] PS 0 CC) (x y : LeafSeriesFractionField 0 CC) : Prop :=
  ∃ (b : ℕ) (g : PS 0 CC), g ∈ O ∧ sK 0 CC ^ b * x = ik g ∧ sK 0 CC ^ b * y = ik (τ g)

variable {O : Subring (PS 0 CC)} {w : Fin 1 → ℤ} {τ : PS 0 CC →ₗ[CC] PS 0 CC}

theorem ik_X_zero_pow₂ (b : ℕ) : (ik (X 0 ^ b : PS 0 CC) : LeafSeriesFractionField 0 CC) = sK 0 CC ^ b := by rw [map_pow]; rfl

theorem expansion_rel_ik {g : PS 0 CC} (hg : g ∈ O) : nn_rel O τ (ik g) (ik (τ g)) := ⟨0, g, hg, by simp, by simp⟩

theorem nn_rel_zero : nn_rel O τ 0 0 := ⟨0, 0, O.zero_mem, by simp, by simp⟩

theorem nn_rel_neg {x y : LeafSeriesFractionField 0 CC} (h : nn_rel O τ x y) : nn_rel O τ (-x) (-y) := by
  obtain ⟨b, g, hg, e, e'⟩ := h
  exact ⟨b, -g, O.neg_mem hg, by rw [map_neg, ← e, mul_neg], by rw [map_neg, map_neg, ← e', mul_neg]⟩

variable (H : nn_T O w τ)
include H

theorem expansion_X_pow_mul (b : ℕ) {g : PS 0 CC} (hg : g ∈ O) : τ (X 0 ^ b * g) = X 0 ^ b * τ g := by
  rw [H.mul _ (O.pow_mem H.X_mem b) _ hg, H.tX]

theorem nn_rel_add {x y x' y' : LeafSeriesFractionField 0 CC} (h : nn_rel O τ x y) (h' : nn_rel O τ x' y') :
    nn_rel O τ (x + x') (y + y') := by
  obtain ⟨b, g, hg, e, f⟩ := h
  obtain ⟨b', g', hg', e', f'⟩ := h'
  refine ⟨b + b', X 0 ^ b' * g + X 0 ^ b * g',
    O.add_mem (O.mul_mem (O.pow_mem H.X_mem _) hg) (O.mul_mem (O.pow_mem H.X_mem _) hg'), ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, ik_X_zero_pow₂, ik_X_zero_pow₂, ← e, ← e']; ring
  · rw [map_add, expansion_X_pow_mul H _ hg, expansion_X_pow_mul H _ hg', map_add, map_mul, map_mul, ik_X_zero_pow₂, ik_X_zero_pow₂, ← f, ← f']; ring

theorem nn_rel_sub {x y x' y' : LeafSeriesFractionField 0 CC} (h : nn_rel O τ x y) (h' : nn_rel O τ x' y') :
    nn_rel O τ (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact nn_rel_add H h (nn_rel_neg h')

theorem nn_rel_mul {x y x' y' : LeafSeriesFractionField 0 CC} (h : nn_rel O τ x y) (h' : nn_rel O τ x' y') :
    nn_rel O τ (x * x') (y * y') := by
  obtain ⟨b, g, hg, e, f⟩ := h
  obtain ⟨b', g', hg', e', f'⟩ := h'
  refine ⟨b + b', g * g', O.mul_mem hg hg', ?_, ?_⟩
  · rw [map_mul, ← e, ← e']; ring
  · rw [H.mul _ hg _ hg', map_mul, ← f, ← f']; ring

theorem nn_rel_sum {ι : Type} (s : Finset ι) {x y : ι → LeafSeriesFractionField 0 CC} (h : ∀ i, nn_rel O τ (x i) (y i)) :
    nn_rel O τ (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nn_rel_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact nn_rel_add H (h a) ih

theorem nn_rel_pow (b : ℕ) : nn_rel O τ (sK 0 CC ^ b) (sK 0 CC ^ b) := by
  have := expansion_rel_ik (τ := τ) (O.pow_mem H.X_mem b)
  rwa [H.tX, ik_X_zero_pow₂] at this

theorem nn_rel_pow_inv (b : ℕ) : nn_rel O τ (sK 0 CC ^ b)⁻¹ (sK 0 CC ^ b)⁻¹ := by
  have h1 : τ 1 = 1 := by simpa using H.tX 0
  have := mul_inv_cancel₀ (pow_ne_zero b (fractionCoord_ne_zero (m := 0) (CC := CC)))
  exact ⟨b, 1, O.one_mem, by rw [this, map_one], by rw [this, h1, map_one]⟩

theorem nn_rel_inv : nn_rel O τ (sK 0 CC)⁻¹ (sK 0 CC)⁻¹ := by simpa using nn_rel_pow_inv H 1

theorem expansion_rel_euler {x y : LeafSeriesFractionField 0 CC} (h : nn_rel O τ x y) : nn_rel O τ (EulerDerivationFractionField w x) (EulerDerivationFractionField w y) := by
  obtain ⟨b, g, hg, e, f⟩ := h
  have e1 := congrArg (EulerDerivationFractionField w) e
  have f1 := congrArg (EulerDerivationFractionField w) f
  rw [fractionEuler_mul, fractionEuler_sK_pow w H.w0, fractionEuler_toFraction] at e1 f1
  refine ⟨b, WeightedEulerOperator w g - b • g, O.sub_mem (H.Euler_mem₂ _ hg) (nsmul_mem hg b), ?_, ?_⟩
  · rw [map_sub, map_nsmul, ← e1, ← e, nsmul_eq_mul]; ring
  · rw [map_sub, map_nsmul, ← H.tEu _ hg, map_sub, map_nsmul, ← f1, ← f, nsmul_eq_mul]; ring

theorem nn_rel_out {y : LeafSeriesFractionField 0 CC} {g : PS 0 CC} (hg : g ∈ O) (h : nn_rel O τ (ik g) y) : y = ik (τ g) := by
  obtain ⟨b, g', -, e, f⟩ := h
  rw [← ik_X_zero_pow₂, ← map_mul] at e
  rw [← toFraction_injective₂ e, expansion_X_pow_mul H _ hg, map_mul, ik_X_zero_pow₂] at f
  exact mul_left_cancel₀ (pow_ne_zero b fractionCoord_ne_zero) f

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
