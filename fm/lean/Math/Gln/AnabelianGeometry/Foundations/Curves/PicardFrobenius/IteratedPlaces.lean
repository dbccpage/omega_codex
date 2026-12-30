import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ReductionOfValues

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section RVb
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem val_push_semilinear (s : ConstantPreservingAut₃ K L) (g : K → K) (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (g d))
    (Q : HPlace K L) {x : L} {d : K} (h : Val Q x d) : Val (HPlace.push s Q) (s.σ x) (g d) := by
  show (HPlace.push s Q).1.valuation (s.σ x - algebraMap K L (g d)) < 1
  have e : s.σ.symm (s.σ x - algebraMap K L (g d)) = x - algebraMap K L d := by
    rw [RingEquiv.symm_apply_eq, map_sub, hs]
  have h2 := (HPlace.push_lt_iff s Q (s.σ x - algebraMap K L (g d)) 1).2 (by
    rw [e, map_one, map_one]; exact h)
  simpa using h2

theorem valuationSubring_pow_mem_iff₇ (V : ValuationSubring K) {n : ℕ} (hn : n ≠ 0) (x : K) : x ^ n ∈ V ↔ x ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff hn

def IteratedFrobeniusEmbedding {l : ℕ} [ExpChar K l] (m : ℕ) (s0 : ConstantPreservingAut₃ κ F) (ι : F →+* K) : ℕ → (F →+* K)
  | 0 => ι
  | k + 1 => (iterateFrobenius K l m).comp ((IteratedFrobeniusEmbedding (l := l) m s0 ι k).comp s0.σ.symm.toRingHom)

theorem val_iterate_push_iteratedFrobeniusEmbedding {l : ℕ} [ExpChar K l] (m : ℕ) (s : ConstantPreservingAut₃ K L) (s0 : ConstantPreservingAut₃ κ F)
    (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ m))
    (hs0 : ∀ z, s.σ (algebraMap F L z) = algebraMap F L (s0.σ z)) (ι : F →+* K) (Q : HPlace K L)
    (hQ : ∀ z, Val Q (algebraMap F L z) (ι z)) :
    ∀ k z, Val ((HPlace.push s)^[k] Q) (algebraMap F L z) (IteratedFrobeniusEmbedding (l := l) m s0 ι k z) := by
  intro k
  induction k with
  | zero => exact hQ
  | succ k ih =>
    intro z
    rw [Function.iterate_succ_apply']
    have h := val_push_semilinear s (fun d => d ^ l ^ m) hs _ (ih (s0.σ.symm z))
    rw [hs0, RingEquiv.apply_symm_apply] at h
    exact h

theorem comap_iteratedFrobeniusEmbedding {l : ℕ} [ExpChar K l] (hl : l ≠ 0) (m : ℕ) (s0 : ConstantPreservingAut₃ κ F) (ι : F →+* K) (V : ValuationSubring K)
    (W : HPlace κ F) (hW : V.comap ι = W.1) : ∀ k, V.comap (IteratedFrobeniusEmbedding (l := l) m s0 ι k) = ((HPlace.push s0)^[k] W).1 := by
  intro k
  induction k with
  | zero => exact hW
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    ext z
    show (iterateFrobenius K l m) (IteratedFrobeniusEmbedding (l := l) m s0 ι k (s0.σ.symm z)) ∈ V ↔
      s0.σ.symm z ∈ ((HPlace.push s0)^[k] W).1
    rw [iterateFrobenius_def, valuationSubring_pow_mem_iff₇ V (pow_ne_zero _ hl), ← ih]
    rfl

end RVb
end PadicSections.G.LocalCurveModels
