import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Reduction

noncomputable section

namespace PadicSections
namespace G

private lemma eq_zero_of_pow_eq_self_of_valuation_lt_one {L : Type} [Field L] (s : ValuationSubring L) (d : L) (m : ℕ)
    (hm : 1 < m) (hd : d ^ m = d) (hv : s.valuation d < 1) : d = 0 := by
  by_contra hne
  have h0 : s.valuation d ≠ 0 := by simpa using hne
  have hpow : s.valuation d ^ (m - 1) * s.valuation d = 1 * s.valuation d := by
    rw [← pow_succ, Nat.sub_add_cancel hm.le, ← map_pow, hd, one_mul]
  have h1 : s.valuation d ^ (m - 1) = 1 := mul_right_cancel₀ h0 hpow
  have h2 : s.valuation d ^ (m - 1) < 1 := pow_lt_one₀ zero_le hv (by omega)
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem inertiaFixesConstants_holds : InertiaFixesConstants₂ := by
  intro p _ K _ _ g s hg c hc
  obtain ⟨n, hn, hcn⟩ := hc
  have hm : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have key : ∀ c' : HE.Cl K, c' ^ (p ^ n) = c' → c' ∈ s → g c' = c' := by
    intro c' h1 h2
    have hd : (g c' - c') ^ (p ^ n) = g c' - c' := by
      rw [sub_pow_char_pow, ← map_pow, h1]
    have := eq_zero_of_pow_eq_self_of_valuation_lt_one s (g c' - c') (p ^ n) hm hd (hg.2 c' h2)
    exact sub_eq_zero.mp this
  rcases s.mem_or_inv_mem c with h | h
  · exact key c hcn h
  · have h' := key c⁻¹ (by rw [inv_pow, hcn]) h
    rw [map_inv₀] at h'
    exact inv_inj.mp h'

end G
end PadicSections
