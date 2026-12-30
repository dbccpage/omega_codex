import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.PullbackOrder

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {K : Type} [Field K]

theorem inertAt_inv_mul_of_pow_congruence (g1 g2 : HE.GK K) (w : ValuationSubring (HE.Cl K)) (Q : ℕ)
    (h1s : ∀ a, g1 a ∈ w ↔ a ∈ w) (h1v : ∀ a ∈ w, w.valuation (g1 a - a ^ Q) < 1)
    (h2s : ∀ a, g2 a ∈ w ↔ a ∈ w) (h2v : ∀ a ∈ w, w.valuation (g2 a - a ^ Q) < 1) :
    HE.InertAt (g1⁻¹ * g2) w := by
  have hinv : ∀ b, g1⁻¹ b ∈ w ↔ b ∈ w := fun b => by
    rw [← h1s (g1⁻¹ b)]; simp
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · simp only [AlgEquiv.mul_apply]
    rw [hinv, h2s]
  · rw [← valuation_aut_lt_one_iff_of_mem_iff g1 w w h1s, map_sub]
    simp only [AlgEquiv.mul_apply]
    rw [show g1 (g1⁻¹ (g2 a)) = g2 a by simp]
    exact valuation_sub_lt_one_of_sub_lt_one w (h2v a ha) (h1v a ha)

theorem valuation_pow_sub_pow_lt_one₂ (w : ValuationSubring (HE.Cl K)) {b c : HE.Cl K} (hb : b ∈ w) (hc : c ∈ w)
    (h : w.valuation (b - c) < 1) (q : ℕ) : w.valuation (b ^ q - c ^ q) < 1 := by
  set s := ∑ i ∈ Finset.range q, b ^ i * c ^ (q - 1 - i) with hsdef
  have hs : b ^ q - c ^ q = (b - c) * s := by rw [hsdef, mul_comm, geom_sum₂_mul]
  have hsw : s ∈ w := w.toSubring.sum_mem fun i _ => w.mul_mem _ _ (w.pow_mem hb _) (w.pow_mem hc _)
  rw [hs, map_mul]
  calc w.valuation (b - c) * w.valuation s ≤ w.valuation (b - c) * 1 :=
        mul_le_mul_of_nonneg_left ((w.valuation_le_one_iff _).2 hsw) zero_le
    _ = w.valuation (b - c) := mul_one _
    _ < 1 := h


theorem frobenius_pow_stabilizes_and_congruent (F : HE.GK K) (w : ValuationSubring (HE.Cl K)) (q : ℕ)
    (hs : ∀ a, F a ∈ w ↔ a ∈ w) (hv : ∀ a ∈ w, w.valuation (F a - a ^ q) < 1) :
    ∀ r : ℕ, (∀ a, (F ^ r) a ∈ w ↔ a ∈ w) ∧ ∀ a ∈ w, w.valuation ((F ^ r) a - a ^ (q ^ r)) < 1
  | 0 => ⟨fun a => by simp, fun a _ => by simp⟩
  | r + 1 => by
    obtain ⟨ihs, ihv⟩ := frobenius_pow_stabilizes_and_congruent F w q hs hv r
    refine ⟨fun a => by rw [pow_succ', AlgEquiv.mul_apply, hs, ihs], fun a ha => ?_⟩
    rw [pow_succ', AlgEquiv.mul_apply, pow_succ, pow_mul]
    have hb : (F ^ r) a ∈ w := (ihs a).2 ha
    have h2 := valuation_pow_sub_pow_lt_one₂ w hb (w.pow_mem ha _) (ihv a ha) q
    rw [Valuation.map_sub_swap] at h2
    exact valuation_sub_lt_one_of_sub_lt_one w (hv _ hb) h2

end FunctionFieldLFunctionRoots
end G
end PadicSections
