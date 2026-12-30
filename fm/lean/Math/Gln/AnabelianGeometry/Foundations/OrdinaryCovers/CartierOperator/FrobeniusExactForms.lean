import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem qthPowerOfDEqZeroImplication_holds (q : ℕ) : QthPowerOfDEqZeroImplication.{u} q := by
  intro hF hDU hDt _ k F _ _ _ _ _ hq hfun V t ht f hdf
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have : CharP F (n + 1) := charP_of_injective_algebraMap (algebraMap k F).injective (n + 1)
  have : Fact (n + 1).Prime := ⟨hq⟩
  have hnat : ∀ m : ℕ, ((m : F)) ^ (n + 1) = m := fun m => by rw [← frobenius_def, map_natCast]
  have hne : ∀ m : ℕ, m < n → ((m : F) + 1) ≠ 0 := by
    intro m hm h0
    have h1 : (((m + 1 : ℕ)) : F) = 0 := by push_cast; exact h0
    rw [CharP.cast_eq_zero_iff F (n + 1)] at h1
    have := Nat.le_of_dvd (Nat.succ_pos _) h1
    omega
  obtain ⟨g, hg⟩ := hF k F hq hfun V t ht f
  have h2 : (∑ j : Fin (n + 1), ((j : ℕ) : F) * g j ^ (n + 1) * t ^ ((j : ℕ) - 1)) • dd (k := k) t = 0 := by
    rw [← DlogFrobeniusDerivation.dd_frobenius_decomposition, ← hg]; exact hdf
  have hH := (smul_eq_zero.1 h2).resolve_right (hDt k F hq hfun V t ht)
  let g' : Fin (n + 1) → F := fun m =>
    if h : (m : ℕ) + 1 < n + 1 then (((m : ℕ) : F) + 1) * g ⟨(m : ℕ) + 1, h⟩ else 0
  have hsum : ∑ m : Fin (n + 1), g' m ^ (n + 1) * t ^ (m : ℕ) =
      ∑ j : Fin (n + 1), ((j : ℕ) : F) * g j ^ (n + 1) * t ^ ((j : ℕ) - 1) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hl : g' (Fin.last n) = 0 := by simp [g']
    rw [hl, zero_pow (Nat.succ_ne_zero n), zero_mul, add_zero]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) + 1 < n + 1 := by have := i.isLt; omega
    have hs : (⟨(i : ℕ) + 1, hi⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp)
    simp only [g', Fin.val_castSucc, dif_pos hi, hs, Fin.val_succ, Nat.add_sub_cancel, mul_pow]
    have hc : (((i : ℕ) : F) + 1) ^ (n + 1) = ((i : ℕ) : F) + 1 := by
      have := hnat ((i : ℕ) + 1); push_cast at this; exact this
    rw [hc]; push_cast; ring
  have hU := hDU k F hq hfun V t ht g' 0 (by rw [hsum, hH]; simp)
  have hz : ∀ i : Fin n, g i.succ = 0 := by
    intro i
    have hi : (i : ℕ) + 1 < n + 1 := by have := i.isLt; omega
    have hs : (⟨(i : ℕ) + 1, hi⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp)
    have h3 := congrFun hU i.castSucc
    simp only [g', Fin.val_castSucc, dif_pos hi, hs, Pi.zero_apply] at h3
    exact (mul_eq_zero.1 h3).resolve_left (hne _ i.isLt)
  refine ⟨g 0, ?_⟩
  rw [hg, Fin.sum_univ_succ]
  simp [hz]

end Z
end PadicSections
