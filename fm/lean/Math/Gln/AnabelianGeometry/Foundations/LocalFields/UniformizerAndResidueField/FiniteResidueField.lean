import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.NormOneUnits.FiniteQuotient
noncomputable section
open Classical
namespace PadicSections.G.ResidueFieldPower
open PadicSections.G.SectionDatumSenTheory PadicSections.G.PadicUnitGroups

variable {l : ℕ} [hl : Fact l.Prime]

theorem pw (x : ℂ_[l]) (hx : ‖x - 1‖ < 1) (t : ℕ) : ‖x ^ t - 1‖ < 1 := by
  have hx1 : ‖x‖ = 1 := norm_eq_one_of_norm_sub_one_lt₅ x hx
  induction t with
  | zero => simp
  | succ t ih =>
    have e : x ^ (t + 1) - 1 = x ^ t * (x - 1) + (x ^ t - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ih)
    rw [norm_mul, norm_pow, hx1, one_pow, one_mul]; exact hx

theorem exists_norm_pow_primePow_sub_lt_one (k : FinitePadicSubfield l) : ∃ f > 0, (∀ a ∈ k.1, ‖a‖ = 1 → ‖a ^ (l ^ f - 1) - 1‖ < 1) ∧
    ∀ a ∈ k.1, ‖a‖ ≤ 1 → ‖a ^ (l ^ f) - a‖ < 1 := by
  set N := Nat.card (NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)) with hN
  have := finite_normOneUnits_quotient k
  have hN0 : 0 < N := Nat.card_pos
  have hcop : Nat.Coprime l N := (Nat.Prime.coprime_iff_not_dvd hl.out).2 (not_dvd_card_normOneUnits_quotient k)
  refine ⟨Nat.totient N, Nat.totient_pos.2 hN0, ?_⟩
  have hq1 : 1 ≤ l ^ Nat.totient N := Nat.one_le_pow _ _ hl.out.pos
  have hdvd : N ∣ l ^ Nat.totient N - 1 :=
    (Nat.modEq_iff_dvd' hq1).1 (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨t, ht⟩ := hdvd
  have hu : ∀ a ∈ k.1, ‖a‖ = 1 → ‖a ^ (l ^ Nat.totient N - 1) - 1‖ < 1 := by
    intro a ha h1
    rw [ht, pow_mul]
    exact pw _ (norm_pow_card_quotient_sub_one_lt k a ha h1) t
  refine ⟨hu, ?_⟩
  intro a ha h1
  rcases h1.lt_or_eq with h | h
  · refine lt_of_le_of_lt (by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])) (max_lt ?_ h)
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by have := hl.out.pos; positivity)
  · have e : a ^ (l ^ Nat.totient N) - a = a * (a ^ (l ^ Nat.totient N - 1) - 1) := by
      conv_lhs => rw [show l ^ Nat.totient N = (l ^ Nat.totient N - 1) + 1 by omega]
      ring
    rw [e, norm_mul, h, one_mul]; exact hu a ha h
end PadicSections.G.ResidueFieldPower
