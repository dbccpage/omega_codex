import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Averaging

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem BSplitE5_main : BSplitA_Eigen := by
  intro p l k F E _ _ _ _ _ _ _ _ _ hp hl hlp hF hE c ω hω
  obtain ⟨ζ, hζ⟩ := BSplitE1_zeta (k := k) hp hl hlp
  obtain ⟨σ, hσ⟩ := BSplitE1_aut hl.pos c (algebraMap k F ζ)
    (by rw [← map_pow, hζ.pow_eq_one, map_one])
  obtain ⟨θ, hθ⟩ := BSplitE4_rep hp hl hlp hF hE c ω
  have hlk : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  have hit : ∀ n, (⇑(BSplitE2_P (k := k) σ))^[n] ω ∈ holo k E := by
    intro n
    induction n with
    | zero => exact hω
    | succ n ih => rw [Function.iterate_succ_apply']; exact BSplitE2_holo σ _ ih
  have e1 : ∀ n, (⇑(BSplitE2_P (k := k) σ))^[n] ω =
      ∑ i ∈ Finset.range l, (ζ ^ i) ^ n • (c.y ^ i • pull E (θ i)) := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero_apply, hθ]; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := BSplitE3_act c ζ σ hσ i (θ i) 1
      rw [Function.iterate_one] at h1
      rw [BSplitE2_ksmul, h1, smul_smul, pow_one, ← pow_succ]
  have hsum : ∑ n ∈ Finset.range l, (⇑(BSplitE2_P (k := k) σ))^[n] ω =
      (l : k) • pull E (θ 0) := by
    rw [Finset.sum_congr rfl (fun n _ => e1 n), Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b hb hb0
      have hbl := Finset.mem_range.1 hb
      have hcop : b.Coprime l :=
        ((Nat.Prime.coprime_iff_not_dvd hl).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hbl)).symm
      rw [(hζ.pow_of_coprime b hcop).geom_sum_eq_zero hl.one_lt, zero_smul]
    · intro h; exact absurd (Finset.mem_range.2 hl.pos) h
  refine ⟨θ 0, ?_, ?_⟩
  · have e2 : pull E (θ 0) = (l : k)⁻¹ • ∑ n ∈ Finset.range l, (⇑(BSplitE2_P (k := k) σ))^[n] ω := by
      rw [hsum, smul_smul, inv_mul_cancel₀ hlk, one_smul]
    rw [e2]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ => hit n)
  · obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := hl.pos; omega⟩
    rw [hθ, show Finset.range l = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ', pow_zero,
      one_smul, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i + 1, by omega, ?_, θ (i + 1), rfl⟩
    have := Finset.mem_range.1 hi
    omega

end G
end PadicSections
