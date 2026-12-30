import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace IntegralPower

open Polynomial

theorem exists_pow_isIntegral {R L : Type} [CommRing R] [Field L] [Algebra R L]
    (O : Subalgebra R L) (hO : ∀ x ∈ O, IsIntegral R x) (A : Set L) (E : L) (hE : E ∈ O)
    (hA : ∀ a ∈ A, ∃ N : ℕ, E ^ N * a ∈ O) (p : L[X]) (hp : p.Monic) (hc : ∀ i, p.coeff i ∈ A)
    {z : L} (hz : p.eval z = 0) : ∃ N : ℕ, IsIntegral R (E ^ N * z) := by
  classical
  choose Nf hNf using fun i => hA (p.coeff i) (hc i)
  set d := p.natDegree with hd
  set N := ∑ i ∈ Finset.range (d + 1), Nf i
  have hle : ∀ i ≤ d, Nf i ≤ N := fun i hi =>
    Finset.single_le_sum (f := Nf) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hcO : ∀ i ≤ d, E ^ N * p.coeff i ∈ O := fun i hi => by
    have h1 : E ^ N * p.coeff i = E ^ (N - Nf i) * (E ^ Nf i * p.coeff i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle i hi)]
    rw [h1]; exact mul_mem (pow_mem hE _) (hNf i)
  set q := p.scaleRoots (E ^ N)
  have hqO : ∀ n, q.coeff n ∈ O := by
    intro n
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n d with h | h | h
    · obtain ⟨j, h1⟩ : ∃ j, d - n = j + 1 := ⟨d - n - 1, by omega⟩
      have h2 : p.coeff n * (E ^ N) ^ (p.natDegree - n) =
          (E ^ N * p.coeff n) * (E ^ N) ^ j := by
        rw [← hd, h1, pow_succ']; ring
      rw [h2]; exact mul_mem (hcO n h.le) (pow_mem (pow_mem hE _) _)
    · rw [h, ← hd, hp.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact zero_mem _
  have hlift : q ∈ lifts (algebraMap O L) := by
    rw [lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hqO n⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ :=
    lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff _).mpr hp)
  have hint : IsIntegral O (E ^ N * z) :=
    ⟨q', hq'm, by rw [← eval_map, hq'map, scaleRoots_eval_mul, hz, mul_zero]⟩
  have : Algebra.IsIntegral R O :=
    ⟨fun x => (isIntegral_algHom_iff O.val Subtype.val_injective).mp (hO x x.2)⟩
  exact ⟨N, isIntegral_trans _ hint⟩

end IntegralPower
end G
end PadicSections
