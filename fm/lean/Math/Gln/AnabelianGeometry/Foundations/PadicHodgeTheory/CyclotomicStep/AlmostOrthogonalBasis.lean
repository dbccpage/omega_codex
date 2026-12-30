import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.ActionBound
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.BinomialInversion
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem nat_eq_of_lt_of_eq_add_mul (n s s' : ℕ) (hs : s < n) (hs' : s' < n) (t : ℤ)
    (h : (s : ℤ) = (s' : ℤ) + (n : ℤ) * t) : s = s' :=
  congrArg Fin.val (fin_eq_of_eq_add_mul n ⟨s, hs⟩ ⟨s', hs'⟩ t h)

theorem T3a_c3 (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l])
    (hz : IsPrimitiveRoot z (l ^ (M + 1))) (a : ℕ → ℂ_[l]) (ha : ∀ i, a i ∈ PadicCyclotomicLayer l M) (j : ℕ)
    (hj : j < l) : ‖z - 1‖ ^ (l - 1) * ‖a j‖ ≤ ‖∑ i ∈ Finset.range l, a i * z ^ i‖ := by
  obtain ⟨hP0, hP1⟩ := T3a_Pbd hG1 M z hz
  set S := ‖∑ i ∈ Finset.range l, a i * z ^ i‖ with hS
  set b : ℕ → ℂ_[l] := fun s => ∑ i ∈ Finset.range l, a i * 1 ^ (i - s) * (i.choose s : ℂ_[l]) with hb
  have hsum : ∑ i ∈ Finset.range l, a i * z ^ i = ∑ s ∈ Finset.range l, b s * (z - 1) ^ s := by
    have := T3a_shift (z - 1) 1 a l
    rwa [sub_add_cancel] at this
  have hbmem : ∀ s, b s ∈ PadicCyclotomicLayer l M := fun s => T3a_shift_mem _ 1 (one_mem _) a ha l s
  have hort := norm_mul_le_norm_sum_of_incongruent (Finset.range l) b (fun s => (z - 1) ^ s) (fun s => (s : ℤ)) ‖z - 1‖
    (l : ℤ) hP0 hP1 (fun k _ => by simp [norm_pow])
    (fun i hi j hj t h => nat_eq_of_lt_of_eq_add_mul l i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) t h)
    (fun k _ hk => T3a_fval hG1 M hM z hz (b k) (hbmem k) hk)
  rw [← hsum] at hort
  have hPl : 0 < ‖z - 1‖ ^ (l - 1) := pow_pos hP0 _
  have hbb : ∀ s < l, ‖b s‖ ≤ S / ‖z - 1‖ ^ (l - 1) := by
    intro s hs
    rw [le_div_iff₀ hPl]
    have h1 := hort s (Finset.mem_range.2 hs)
    rw [norm_mul, norm_pow] at h1
    have h2 : ‖z - 1‖ ^ (l - 1) ≤ ‖z - 1‖ ^ s := pow_le_pow_of_le_one hP0.le hP1.le (by omega)
    calc ‖b s‖ * ‖z - 1‖ ^ (l - 1) ≤ ‖b s‖ * ‖z - 1‖ ^ s :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ S := h1
  have hinv := T3a_inv a l j hj
  have hle := T3a_shift_le (-1) (by simp) b l j (S / ‖z - 1‖ ^ (l - 1))
    (div_nonneg (norm_nonneg _) hPl.le) hbb
  rw [← hinv] at hle
  rw [mul_comm, ← le_div_iff₀ hPl]
  exact hle

end PadicSections.G.SectionDatumSenTheory
