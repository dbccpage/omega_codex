import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Steps
import Gln.GaussianModel.Cohomology.Weil.PowerSums
import Mathlib.FieldTheory.Finite.GaloisField

namespace GeneralLinearForms.Link.V
open GaussianCohomology.Weil

theorem pow_inj' {p j k : ℕ} (hp : p.Prime) (h : (p : ℝ) ^ j = p ^ k) : j = k := Nat.pow_right_injective hp.two_le (by exact_mod_cast h)

theorem s_uniq : St_uniq := by
  classical
  intro d c S N α N' α' h h' p l l' hp j hj
  obtain ⟨w, k⟩ := h p l hp
  obtain ⟨w', k'⟩ := h' p l' hp
  have : Fact p.Prime := ⟨hp⟩
  have e (m : ℕ) : ∑ i ∈ .range (2 * d + 1), (-1 : ℂ) ^ i * powerSum (α i p) (m + 1) = ∑ i ∈ .range (2 * d + 1), (-1 : ℂ) ^ i * powerSum (α' i p) (m + 1) :=
    (k _ _ (GaloisField.card p (m + 1) m.succ_ne_zero)).symm.trans (k' _ _ (GaloisField.card p (m + 1) m.succ_ne_zero))
  ext a
  by_cases ha : ‖a‖ ^ 2 = p ^ j
  swap
  · rw [Multiset.count_eq_zero.2 fun x => ha (w j a x), Multiset.count_eq_zero.2 fun x => ha (w' j a x)]
  have a0 : a ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < p ^ j := pow_pos (by exact_mod_cast hp.pos) _
    simp [← ha] at this
  obtain ⟨n, f, hf⟩ := exists_isolate (∑ i ∈ .range (2 * d + 1), (α i p + α' i p)) a
  have key (β : ℕ → Multiset ℂ) (u : ∀ i, ∀ a ∈ β i, ‖a‖ ^ 2 = p ^ i) (s : ∀ i, β i ≤ α i p + α' i p) :
      (-1 : ℂ) ^ j * ((β j).count a * a) = ∑ t ∈ .range n, (∑ i ∈ .range (2 * d + 1), (-1 : ℂ) ^ i * powerSum (β i) (t + 1)) * f t := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega)) fun i hi ne => ?_, ← hf, pow_one]
    · exact Multiset.subset_of_le ((s j).trans (Finset.single_le_sum (f := fun i => α i p + α' i p) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))))
    · rw [← hf _ (Multiset.subset_of_le ((s i).trans (Finset.single_le_sum (f := fun i => α i p + α' i p) (fun _ _ => zero_le) hi))),
        Multiset.count_eq_zero.2 fun x => ne (pow_inj' hp ((u i a x).symm.trans ha))]
      simp
  have := (key (α · p) w fun _ => Multiset.le_add_right ..).trans ((Finset.sum_congr rfl fun t _ => by rw [e]).trans (key (α' · p) w' fun _ => Multiset.le_add_left ..).symm)
  exact_mod_cast mul_right_cancel₀ a0 (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) this)

end GeneralLinearForms.Link.V
