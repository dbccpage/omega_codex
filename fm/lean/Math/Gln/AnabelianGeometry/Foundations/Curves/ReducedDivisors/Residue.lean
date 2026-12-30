import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.Residues.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.Residues.ReducedDivisor

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem residueFormVanishes_holds : ResidueFormVanishes := by
  intro p k F _ _ _ _ _ hp hp2 hFb hFF hS r hr B u e g₀ g₁ g₂ η₂ hB hu he1 he2 hg0 hg1 hη heq h hh
  have hu' := inL_of_mem_LSp₂ hu
  have hη' := PadicSections.Y.formIn_of_mem hη
  have hc : ((e * (e + 1) / 2 : ℕ) : k) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    have h2 : e * (e + 1) / 2 * 2 = e * (e + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self e).two_dvd
    have h3 : p ∣ e * (e + 1) := h2 ▸ dvd_mul_of_dvd_left h0 2
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
    · have := Nat.le_of_dvd (by omega) h4; omega
    · have := Nat.le_of_dvd (by omega) h4; omega
  obtain ⟨-, hsum⟩ := hS k F hFF r hr (g₂ • dd (k := k) h)
  rw [finsum_eq_sum_of_support_subset _ (s := B.support) ?_] at hsum
  · rw [Finset.sum_congr rfl (fun V hV => MResE_in (hr V) hB hu' e _ hg0 hg1 hη' hh heq hV),
      ← Finset.mul_sum] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left hc
  · intro V hV
    by_contra hn
    exact hV (MResE_out (hr V) hB hu' e _ hg0 hg1 hη' hh heq hn)

end G
end PadicSections
