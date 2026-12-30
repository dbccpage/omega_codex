import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.ProjectionBound
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.PrimitiveRootNorm
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem padicComplex_exists_primitiveRoot_prime_pow (M : ℕ) : ∃ z : ℂ_[l], IsPrimitiveRoot z (l ^ (M + 1)) := by
  have : NeZero ((l : ℂ_[l])) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] (l ^ (M + 1))

def chosenPrimitiveRoot (l : ℕ) [Fact l.Prime] (M : ℕ) : ℂ_[l] := Classical.choose (padicComplex_exists_primitiveRoot_prime_pow (l := l) M)

theorem chosenPrimitiveRoot_spec (M : ℕ) : IsPrimitiveRoot (chosenPrimitiveRoot l M) (l ^ (M + 1)) :=
  Classical.choose_spec (padicComplex_exists_primitiveRoot_prime_pow (l := l) M)

theorem chosenPrimitiveRoot_rel (hG1 : G1) (M : ℕ) : ‖chosenPrimitiveRoot l (M + 1) - 1‖ ^ l = ‖chosenPrimitiveRoot l M - 1‖ := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hz := chosenPrimitiveRoot_spec (l := l) (M + 1)
  have h := T3a_Ppow hG1 (M + 1) 1 (by omega) _ hz
  rw [pow_one] at h
  have hy : IsPrimitiveRoot (chosenPrimitiveRoot l (M + 1) ^ l) (l ^ (M + 1)) := by
    have := hz.pow_of_dvd hl0 (dvd_pow_self l (by omega : M + 1 + 1 ≠ 0))
    rwa [pow_succ l (M + 1), Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hl0)] at this
  rw [← h]
  exact G1_A_prim (pow_pos (Nat.pos_of_ne_zero hl0) _) (chosenPrimitiveRoot_spec M) hy

theorem chosenPrimitiveRoot_bd (hG1 : G1) (M : ℕ) : 0 < ‖chosenPrimitiveRoot l M - 1‖ ∧ ‖chosenPrimitiveRoot l M - 1‖ < 1 :=
  T3a_Pbd hG1 M _ (chosenPrimitiveRoot_spec M)

theorem chosenPrimitiveRoot_le (hG1 : G1) (M : ℕ) : ‖chosenPrimitiveRoot l M - 1‖ ≤ ‖chosenPrimitiveRoot l (M + 1) - 1‖ := by
  rw [← chosenPrimitiveRoot_rel hG1 M]
  obtain ⟨h0, h1⟩ := chosenPrimitiveRoot_bd hG1 (l := l) (M + 1)
  exact pow_le_of_le_one h0.le h1.le (Fact.out : l.Prime).ne_zero

theorem cyclotomicLayer_mono {a b : ℕ} (h : a ≤ b) : PadicCyclotomicLayer l a ≤ PadicCyclotomicLayer l b := by
  unfold PadicCyclotomicLayer
  apply IntermediateField.adjoin.mono
  intro y hy
  simp only [Set.mem_setOf_eq] at hy ⊢
  obtain ⟨c, hc⟩ := pow_dvd_pow l h
  rw [hc, pow_mul, hy, one_pow]

end PadicSections.G.SectionDatumSenTheory
