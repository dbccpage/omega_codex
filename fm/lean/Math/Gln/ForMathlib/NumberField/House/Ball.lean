import Gln.ForMathlib.NumberField.House.Bounds
import Gln.ForMathlib.Polynomial.Multivariate.TotalDegree
import Gln.ForMathlib.NumberField.House.MeanLogNorm
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F]

def logHouse (x : 𝓞 F) : ℝ := Real.posLog (house (x : F))

theorem logHouse_nonneg (x : 𝓞 F) : 0 ≤ logHouse x := Real.posLog_nonneg

theorem logHouse_natCast (m : ℕ) : logHouse (m : 𝓞 F) = Real.log m := by
  simp [logHouse, house, Real.log_of_nat_eq_posLog]

theorem logHouse_one : logHouse (1 : 𝓞 F) = 0 := by
  simpa using logHouse_natCast (F := F) 1

theorem exp_logHouse (x : 𝓞 F) : Real.exp (logHouse x) = max 1 (house (x : F)) := by
  rw [logHouse, Real.posLog_eq_log_max_one (house_nonneg _), Real.exp_log (by positivity)]

theorem house_le_exp_logHouse (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHouse x) :=
  exp_logHouse x ▸ le_max_right _ _

theorem logHouse_le_of_house_le {x : 𝓞 F} {t : ℝ} (ht : 0 ≤ t) (h : house (x : F) ≤ Real.exp t) :
    logHouse x ≤ t := by
  rw [← Real.exp_le_exp, exp_logHouse]
  exact max_le (Real.one_le_exp ht) h

theorem logHouse_mul_le (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y :=
  (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (house_nonneg _))
    (house_mul_le (x : F) y)).trans Real.posLog_mul

theorem logHouse_add_le (x y : 𝓞 F) :
    logHouse (x + y) ≤ max (logHouse x) (logHouse y) + Real.log 2 := by
  refine logHouse_le_of_house_le (by positivity [logHouse_nonneg x])
    ((house_add_le (x : F) y).trans ?_)
  grw [Real.exp_add, Real.exp_log two_pos, mul_two, house_le_exp_logHouse, house_le_exp_logHouse]
  gcongr <;> simp

theorem logHouse_le_iff {x : 𝓞 F} {B : ℝ} (hB : 0 ≤ B) :
    logHouse x ≤ B ↔ ∀ v : InfinitePlace F, v x ≤ Real.exp B := by
  rw [← Real.exp_le_exp, exp_logHouse, max_le_iff, and_iff_right (Real.one_le_exp hB),
    house_le_iff_forall_embedding, InfinitePlace.le_iff_le]

theorem meanLogAbs_le_logHouse (x : 𝓞 F) : meanLogAbs (x : F) ≤ logHouse x := by
  rw [logHouse, Real.posLog_eq_log_max_one (house_nonneg _)]
  exact meanLogAbs_le_log_of_house_le (le_max_left _ _) (le_max_right _ _)

end WittVanishing

namespace Subring

open WittVanishing

variable {F : Type} [Field F] [NumberField F] (Λ : Subring (𝓞 F))

def logHouseBall (z : ℝ) : Set (𝓞 F) := {x ∈ Λ | logHouse x ≤ z}

theorem mul_mem_logHouseBall {x y : 𝓞 F} {w z : ℝ} (hx : x ∈ Λ.logHouseBall w)
    (hy : y ∈ Λ.logHouseBall z) :
    x * y ∈ Λ.logHouseBall (w + z) :=
  ⟨mul_mem hx.1 hy.1, (logHouse_mul_le x y).trans (add_le_add hx.2 hy.2)⟩

theorem zero_mem_logHouseBall {z : ℝ} (hz : 0 ≤ z) : 0 ∈ Λ.logHouseBall z :=
  ⟨zero_mem _, by simpa [logHouse, house]⟩

theorem one_mem_logHouseBall {z : ℝ} (hz : 0 ≤ z) : 1 ∈ Λ.logHouseBall z :=
  ⟨one_mem _, logHouse_one.trans_le hz⟩

theorem logHouseBall_mono {w z : ℝ} (hwz : w ≤ z) : Λ.logHouseBall w ⊆ Λ.logHouseBall z :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hwz⟩

variable {Λ} {a b : 𝓞 F} {x y z : ℝ}

theorem add_mem_logHouseBall (ha : a ∈ Λ.logHouseBall x) (hb : b ∈ Λ.logHouseBall y)
    (hx : x + 1 ≤ z) (hy : y + 1 ≤ z) : a + b ∈ Λ.logHouseBall z :=
  have le : max (logHouse a) (logHouse b) ≤ z - 1 :=
    max_le (by linarith [ha.2]) (by linarith [hb.2])
  ⟨add_mem ha.1 hb.1, by linarith [logHouse_add_le a b, Real.log_two_lt_d9]⟩

theorem neg_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) : -a ∈ Λ.logHouseBall z :=
  ⟨neg_mem ha.1, by simpa [logHouse, house] using ha.2⟩

theorem intCast_mem_logHouseBall_of_le_exp {c : ℤ} (le : |(c : ℝ)| ≤ Real.exp z) (hz : 0 ≤ z) :
    ↑c ∈ Λ.logHouseBall z :=
  ⟨intCast_mem _ c, logHouse_le_of_house_le hz (by simpa)⟩

theorem natCast_mem_logHouseBall {k : ℕ} (le : k ≤ Real.exp z) (hz : 0 ≤ z := by positivity) :
    ↑k ∈ Λ.logHouseBall z :=
  mod_cast intCast_mem_logHouseBall_of_le_exp (c := k) (by simpa) hz

theorem choose_mem_logHouseBall (m k : ℕ) : ↑(m.choose k) ∈ Λ.logHouseBall m := by
  refine natCast_mem_logHouseBall ?_
  grw [← Real.exp_one_pow, ← Real.exp_one_gt_two]
  exact mod_cast m.choose_le_two_pow k

theorem sum_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F}
    (mem : ∀ x, f x ∈ Λ.logHouseBall z) (le : Fintype.card σ ≤ Real.exp y)
    (nonneg : 0 ≤ z + y := by positivity) : ∑ x, f x ∈ Λ.logHouseBall (z + y) := by
  refine ⟨sum_mem fun x _ => (mem x).1, logHouse_le_of_house_le nonneg ?_⟩
  push_cast
  grw [house_sum_le_sum_house, house_le_exp_logHouse, (mem _).2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, le, Real.exp_add, mul_comm]

theorem prod_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F} {z : σ → ℝ}
    (mem : ∀ x, f x ∈ Λ.logHouseBall (z x)) : ∏ x, f x ∈ Λ.logHouseBall (∑ x, z x) := by
  induction (Finset.univ : Finset σ) using Finset.cons_induction with
  | empty => exact Λ.one_mem_logHouseBall le_rfl
  | cons x I _ ih => simpa using Λ.mul_mem_logHouseBall (mem x) ih

theorem pow_mem_logHouseBall (ha : a ∈ Λ.logHouseBall y) (j : ℕ) :
    a ^ j ∈ Λ.logHouseBall (j * y) := by
  simpa using prod_mem_logHouseBall fun _ : Fin j ↦ ha

theorem exists_intCast_eq (ha : a ∈ logHouseBall ⊥ z) :
    ∃ k : ℤ, |(k : ℝ)| ≤ Real.exp z ∧ k = a := by
  obtain ⟨⟨k, rfl⟩, le⟩ := ha
  exact ⟨k, by simpa using (house_le_exp_logHouse _).trans (Real.exp_le_exp.2 le), rfl⟩

end Subring
