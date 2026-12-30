import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs

noncomputable section

namespace Grand.Twisted

open MeasureTheory 𝔸 Matrix

variable {n : ℕ} [HasField n] {E : Type} [NormedAddCommGroup E] (x y : Fin n → 𝔸)

def tw : (Fin n → 𝔸) ≃ₜ+ (Fin n → 𝔸) := 𝔸.mulEquiv (twist n)

theorem tw_apply : tw x = (twist n).1 *ᵥ x := rfl

@[simp] theorem tw_tw : tw (tw x) = x := by rw [tw_apply, tw_apply, mulVec_mulVec, val_twistIn_mul_self, one_mulVec]

theorem tw_dot : tw x ⬝ᵥ y = x ⬝ᵥ tw y := by
  simp only [tw_apply, twist_mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem tw_dot_comm : tw x ⬝ᵥ y = tw y ⬝ᵥ x := (tw_dot x y).trans (dotProduct_comm ..)

@[fun_prop] theorem continuous_tw : Continuous (tw (n := n)) := tw.continuous

theorem integral_tw [NormedSpace ℝ E] (f : (Fin n → 𝔸) → E) : ∫ x, f (tw x) = ∫ x, f x := (integral_mulVec (twist n) f).trans (by simp)

theorem integrable_tw {f : (Fin n → 𝔸) → E} (h : Integrable f) : Integrable fun x => f (tw x) :=
  (measurableEmbedding_mulVec (twist n)).integrable_map_iff.1 (by rw [map_mulVec_volume]; simpa using h)

theorem twist_test [NormedSpace ℝ E] (φ : Test (Fin n) E) : (twist n • φ) x = φ (tw x) := Test.twist_apply φ x

theorem transform_twist (φ : Test (Fin n) ℂ) : Test.transform (twist n • φ) x = Test.transform φ (tw x) := by
  rw [Test.transform_act, absDet_twist, one_smul, transpose_twistIn, tw_apply]

end Grand.Twisted
