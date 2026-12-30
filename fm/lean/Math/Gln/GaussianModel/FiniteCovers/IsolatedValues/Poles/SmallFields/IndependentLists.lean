import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.SmallFields.Fields
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace FiniteCoverTheory.Isolation.Small
open Filter
variable {ι : Type} [Fintype ι]

def Apart (κ Λ : ℕ) (v : ι → ℝ) : Prop := ∀ c : ι → ℤ, c ≠ 0 → (∀ i, |c i| ^ κ ≤ 2 ^ Λ) → 1 ≤ bound κ Λ * |∑ i, c i * v i|

theorem pow_le_of_le {c : ℤ} {j κ Λ : ℕ} (l : j ≤ κ) (h : |c| ^ κ ≤ 2 ^ Λ) : |c| ^ j ≤ 2 ^ Λ := by
  rcases le_total |c| 1 with o | o
  · exact (pow_le_one₀ (abs_nonneg _) o).trans (one_le_pow₀ one_le_two)
  · exact (pow_le_pow_right₀ o l).trans h

namespace Far
variable (F : Far) {f : ι → F.moderate}

theorem sum_eq_zero {c : ι → F.short} :
    ∑ i, F.int (c i) * F.res (f i) = 0 ↔ ∀ κ, ∀ᶠ Λ in F.U, bound κ Λ * |∑ i, (c i).1 Λ * (f i).1 Λ| < 1 := by
  simpa using F.res_eq_zero (f := ∑ i, F.real (c i) * f i)

theorem independent {κ : ℕ} (h : ∀ᶠ Λ in F.U, Apart κ Λ fun i => (f i).1 Λ) : LinearIndependent F.k fun i => F.res (f i) := by
  refine Fintype.linearIndependent_iff.2 fun a (s : ∑ i, a i * F.res (f i) = 0) i => ?_
  obtain ⟨q, c, z, e⟩ := F.denominator a
  have s : ∑ i, F.int (c i) * F.res (f i) = 0 := by simp only [e, mul_assoc, ← Finset.mul_sum, s, mul_zero]
  have : F.int (c i) = 0 := F.int_eq_zero.2 <| by
    filter_upwards [h, F.sum_eq_zero.1 s κ, eventually_all.2 fun i => (c i).2 κ] with Λ h s l
    exact by_contra fun n => s.not_ge (h _ (Function.ne_iff.2 ⟨i, n⟩) l)
  simpa [e, z] using this

theorem apart (h : LinearIndependent F.k fun i => F.res (f i)) : ∀ᶠ κ in atTop, ∀ᶠ Λ in F.U, Apart κ Λ fun i => (f i).1 Λ := by
  by_contra n
  obtain ⟨c, s⟩ := F.slowly (P := fun κ Λ (c : ι → ℤ) => c ≠ 0 ∧ (∀ i, |c i| ^ κ ≤ 2 ^ Λ) ∧ bound κ Λ * |∑ i, c i * (f i).1 Λ| < 1) fun a => by
    obtain ⟨κ, l, n⟩ := frequently_atTop.1 (not_eventually.1 n) a
    filter_upwards [Ultrafilter.eventually_not.2 n, F.ge 1] with Λ n o
    simp only [Apart, not_forall, not_le] at n
    obtain ⟨c, z, b, s⟩ := n
    exact ⟨c, fun j k => ⟨z, fun i => pow_le_of_le (k.trans l) (b i), by grw [bound_mono o (k.trans l)]; exact s⟩⟩
  let d (i : ι) : F.short := ⟨(c · i), fun κ => (s κ).mono fun _ h => h.2.1 i⟩
  have := Fintype.linearIndependent_iff.1 h (fun i => ⟨_, F.int_mem (d i)⟩) (F.sum_eq_zero.2 fun κ => (s κ).mono fun _ h => h.2.2)
  obtain ⟨Λ, z, n, -⟩ := ((eventually_all.2 fun i => F.int_eq_zero.1 (congrArg Subtype.val (this i))).and (s 0)).exists
  exact n (funext z)

theorem relation {x : F.L} {e : ι → F.L} (h : x ∈ Submodule.span F.k (Set.range e)) : ∃ (q : F.short) (c : ι → F.short),
    (∀ᶠ Λ in F.U, 0 < q.1 Λ) ∧ F.res (F.real q * F.rep x - ∑ i, F.real (c i) * F.rep (e i)) = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  obtain ⟨q, c, z, s⟩ := F.denominator a
  refine ⟨q * q, fun i => q * c i, (Ultrafilter.eventually_not.2 (F.int_eq_zero.not.1 z)).mono fun _ => mul_self_pos.2, ?_⟩
  simp [s, Finset.mul_sum, mul_assoc, Subfield.smul_def]

end Far
end FiniteCoverTheory.Isolation.Small
