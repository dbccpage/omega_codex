import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Statement

noncomputable section

namespace PadicSections
namespace G

theorem valuation_pow_sub_pow_lt_one₈ {F : Type} [Field F] (u : ValuationSubring F) (a b : F) (ha : a ∈ u)
    (hb : b ∈ u) (h : u.valuation (a - b) < 1) (q : ℕ) : u.valuation (a ^ q - b ^ q) < 1 := by
  rw [← geom_sum₂_mul, map_mul]
  have hc : (∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)) ∈ u :=
    u.toSubring.sum_mem fun i _ => u.toSubring.mul_mem (u.toSubring.pow_mem ha _)
      (u.toSubring.pow_mem hb _)
  have h1 : u.valuation (∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)) ≤ 1 :=
    u.valuation_le_one ⟨_, hc⟩
  exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h

theorem frobenius_element_pow {E : Type} [Field E] (p : ℕ) (g : HE.GK E) (u : ValuationSubring (HE.Cl E))
    (n : ℕ) (h : HE.Fr p g u n) : ∀ j, 1 ≤ j → HE.Fr p (g ^ j) u (n * j) := by
  obtain ⟨hn, hst, hv⟩ := h
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rw [pow_one, mul_one]; exact ⟨hn, hst, hv⟩
  | succ j hj ih =>
    obtain ⟨hnj, hstj, hvj⟩ := ih
    refine ⟨by nlinarith, fun a => ?_, fun a ha => ?_⟩
    · rw [pow_succ, AlgEquiv.mul_apply, hstj, hst]
    · rw [pow_succ, AlgEquiv.mul_apply]
      have hga : g a ∈ u := (hst a).mpr ha
      have hap : a ^ (p ^ n) ∈ u := u.toSubring.pow_mem ha _
      have e : (g ^ j) (g a) - a ^ p ^ (n * (j + 1)) =
          ((g ^ j) (g a) - (g a) ^ p ^ (n * j)) + ((g a) ^ p ^ (n * j) - (a ^ p ^ n) ^ p ^ (n * j)) := by
        rw [← pow_mul, ← pow_add, mul_add, mul_one, add_comm (n * j) n]; ring
      rw [e]
      exact Valuation.map_add_lt _ (hvj _ hga) (valuation_pow_sub_pow_lt_one₈ u _ _ hga hap (hv a ha) _)

theorem partnerPositivePowStable_holds : PartnerPositivePowStable := by
  intro p l _ K _ D e1 t m b g x k hk hgx
  unfold HE.PartnerPairLimitSetOfLevel HE.PartnerPairLimitSet at *
  simp only [Set.mem_iInter] at hgx ⊢
  intro S hS
  have hc : Continuous (fun q : HE.GK K × HE.RatFuncZModGaloisGroup p => q ^ k) := continuous_pow k
  have h := map_mem_closure hc (hgx S hS) (t := {q | q.1 ∈ HE.GLa l D m b ∧
      q.2 ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m b) ∧ ∃ u ∈ D.PL, HE.below u ∉ S ∧
      ∃ n, HE.CPartner p D e1 t (HE.LevelConstants p l D m b) q.1 u n q.2}) (fun q hq => by
    obtain ⟨h1, h2, u, hu, hS', n, hpart⟩ := hq
    obtain ⟨hfr, i, hti, hk0, W, hW, rest⟩ := hpart
    refine ⟨?_, ?_, u, hu, hS', n * k, ?_⟩
    · simpa using pow_mem h1 k
    · simpa using pow_mem h2 k
    · refine ⟨?_, i, hti, hk0, W, ?_, rest⟩
      · simpa using frobenius_element_pow p q.1 u n hfr k hk
      · simpa using frobenius_element_pow p q.2 W n hW k hk)
  simpa using h

end G
end PadicSections

end
