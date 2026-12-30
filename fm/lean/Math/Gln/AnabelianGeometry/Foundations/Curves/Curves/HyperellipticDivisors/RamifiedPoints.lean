import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.OrderAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem rootMult_one {r : K[X]} (hr : r ≠ 0) {a : K} (h0 : r.IsRoot a)
    (h2 : ¬ (X - Polynomial.C a) ^ 2 ∣ r) : rootMultiplicity a r = 1 := by
  have hpos : 0 < rootMultiplicity a r := (rootMultiplicity_pos hr).2 h0
  have hle : rootMultiplicity a r ≤ 1 := by
    by_contra hlt
    exact h2 ((le_rootMultiplicity_iff hr).1 (by omega))
  omega

theorem ram_fin (C : KCurve K F f) (hf : Squarefree f) (V : B.HPlace K F) {a : K}
    (h : C.IsFirstChartPoint V a 0) : V.1.valuation (C.x - algebraMap K F a) = V.1.valuation C.y ^ 2 := by
  have hfa := on_aff C V h
  have hf0 : f ≠ 0 := hf.ne_zero
  have h1 : rootMultiplicity a f = 1 := by
    refine rootMult_one hf0 (by simp [IsRoot, ← hfa]) ?_
    intro hd2
    have hu := hf (X - Polynomial.C a) (by rw [← pow_two]; exact hd2)
    have := natDegree_eq_zero_of_isUnit hu
    simp at this
  have hv := val_aeval V h.1 hf0
  rw [h1, pow_one, ← C.eq, map_pow] at hv
  exact hv.symm

theorem ram_inf (C : KCurve K F f) (g : ℕ) (hsm : KSmooth f g) (V : B.HPlace K F)
    (h : C.IsSecondChartPoint g V 0 0) :
    V.1.valuation C.x⁻¹ = V.1.valuation (C.y / C.x ^ (g + 1)) ^ 2 := by
  have hf0 : f ≠ 0 := hsm.2.2.1.ne_zero
  have hfd : f.natDegree ≤ 2 * (g + 1) := by rcases hsm.2.2.2 with h | h <;> omega
  have hc := on_inf C g (by omega) V h
  have hdeg : f.natDegree = 2 * g + 1 := by
    rcases hsm.2.2.2 with h' | h'
    · exact h'
    · exfalso
      have : f.leadingCoeff = 0 := by rw [leadingCoeff, h', ← hc]; ring
      exact hf0 (leadingCoeff_eq_zero.1 this)
  have hR0 : reflect (2 * (g + 1)) f ≠ 0 := by
    intro h0
    have := congrArg (fun r => r.coeff 1) h0
    simp only [coeff_reflect, coeff_zero] at this
    rw [revAt_le (by omega), show 2 * (g + 1) - 1 = 2 * g + 1 by omega, ← hdeg] at this
    exact hf0 (leadingCoeff_eq_zero.1 this)
  have h1 : rootMultiplicity 0 (reflect (2 * (g + 1)) f) = 1 := by
    refine rootMult_one hR0 ?_ ?_
    · rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _),
        Nat.sub_zero, show 2 * (g + 1) = 2 * g + 2 by ring, ← hc]; ring
    · intro hd2
      rw [map_zero, sub_zero, X_pow_dvd_iff] at hd2
      have := hd2 1 (by norm_num)
      rw [coeff_reflect, revAt_le (by omega), show 2 * (g + 1) - 1 = 2 * g + 1 by omega,
        ← hdeg] at this
      exact hf0 (leadingCoeff_eq_zero.1 this)
  have hu : V.1.valuation (C.x⁻¹ - algebraMap K F 0) < 1 := h.1
  have hv := val_aeval V hu hR0
  rw [h1, pow_one, ← secondChart_sq_eq_aeval_reflect C (g + 1) hfd, map_pow, map_zero, sub_zero] at hv
  exact hv.symm

theorem ord_all [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (C : KCurve K F f)
    (g : ℕ) (hsm : KSmooth f g) (V : B.HPlace K F) {p q : K[X]}
    (hs : aeval C.x p + aeval C.x q * C.y ≠ 0) :
    ∃ t : F, B.IsUnif V t ∧
      ∃ n : ℤ, V.1.valuation (aeval C.x p + aeval C.x q * C.y) = V.1.valuation t ^ n := by
  have hf := hsm.2.2.1
  have hd : 1 ≤ f.natDegree := by rcases hsm.2.2.2 with h | h <;> omega
  have hfd : f.natDegree ≤ 2 * (g + 1) := by rcases hsm.2.2.2 with h | h <;> omega
  have hU := hUnif K F f g C hsm V
  rcases hPt K F f g C hsm V with ⟨a, b, h⟩ | ⟨w, h⟩
  · by_cases hb : b = 0
    · subst hb
      have ht := hU.2.1 a h
      obtain ⟨k, hk⟩ := ord_fin C hf hd V ht h.1 (ram_fin C hf V h) hs
      exact ⟨_, ht, k, by rw [hk, zpow_natCast]⟩
    · have ht := hU.1 a b h hb
      obtain ⟨k, hk⟩ := ord_fin C hf hd V ht (e := 1) h.1 (pow_one _).symm hs
      exact ⟨_, ht, k, by rw [hk, zpow_natCast]⟩
  · have hu : V.1.valuation C.x⁻¹ < 1 := by simpa using h.1
    have hw := mem_of_sub V h.2
    by_cases hw0 : w = 0
    · subst hw0
      have ht := hU.2.2.2 h
      exact ⟨_, ht, ord_inf C hf hd g hfd V ht hu (ram_inf C g hsm V h) hw hs⟩
    · have ht := hU.2.2.1 w h hw0
      exact ⟨_, ht, ord_inf C hf hd g hfd V ht (e := 1) hu (pow_one _).symm hw hs⟩

end HyperellipticPrincipalDivisors
end K
end PadicSections
