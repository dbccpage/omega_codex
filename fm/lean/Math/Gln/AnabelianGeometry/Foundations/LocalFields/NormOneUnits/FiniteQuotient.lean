import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.NormOneUnits.Compact
namespace PadicSections.G.PadicUnitGroups
open PadicSections.G.SectionDatumSenTheory
theorem finite_normOneUnits_quotient {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) :
    Finite (NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)) := by
  classical
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_normOne₂ k) one_pos
  let toQ : ℂ_[l] → NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k) := fun y =>
    if h : y ∈ k.1 ∧ ‖y‖ = 1 then
      QuotientGroup.mk ⟨Units.mk0 y (by rintro rfl; rw [norm_zero] at h; exact zero_ne_one h.2), h⟩
    else 1
  have hsub : (Set.univ : Set (NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k))) ⊆
      toQ '' t := by
    rintro g -
    obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨t0, ht0, hd⟩ := Set.mem_iUnion₂.mp (hcov (show (u : ℂ_[l]) ∈ {y : ℂ_[l] | y ∈ k.1 ∧ ‖y‖ = 1} from hu))
    have ht0' : t0 ∈ k.1 ∧ ‖t0‖ = 1 := hts ht0
    refine ⟨t0, ht0, ?_⟩
    simp only [toQ, dif_pos ht0']
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have ht00 : t0 ≠ 0 := by rintro rfl; rw [norm_zero] at ht0'; exact zero_ne_one ht0'.2
    show ‖(((Units.mk0 t0 ht00)⁻¹ * u : ℂ_[l]ˣ) : ℂ_[l]) - 1‖ < 1
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have e : t0⁻¹ * (u : ℂ_[l]) - 1 = ((u : ℂ_[l]) - t0) * t0⁻¹ := by field_simp
    rw [e, norm_mul, norm_inv, ht0'.2, inv_one, mul_one, ← dist_eq_norm]
    exact Metric.mem_ball.mp hd
  exact Set.finite_univ_iff.mp ((htf.image toQ).subset hsub)
theorem not_dvd_card_normOneUnits_quotient {l : ℕ} [hl : Fact l.Prime] (k : FinitePadicSubfield l) :
    ¬ l ∣ Nat.card (NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)) := by
  intro hd
  haveI := finite_normOneUnits_quotient k
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)) l hd
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  have hpow : (QuotientGroup.mk u : NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)) ^ l = 1 := by
    have h0 := pow_orderOf_eq_one (QuotientGroup.mk u : NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k))
    rwa [hg] at h0
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hpow
  have hp' : ‖((u : ℂ_[l]ˣ) : ℂ_[l]) ^ l - 1‖ < 1 := by
    have : ‖(((u ^ l : NormOneUnits k) : ℂ_[l]ˣ) : ℂ_[l]) - 1‖ < 1 := hpow
    simpa using this
  have h1 : ‖((u : ℂ_[l]ˣ) : ℂ_[l]) - 1‖ < 1 := norm_sub_one_lt_of_norm_pow_sub_one_lt _ u.2.2.le hp'
  have h2 : (QuotientGroup.mk u : NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)) = 1 := by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact h1
  rw [h2, orderOf_one] at hg
  exact hl.out.one_lt.ne hg
theorem norm_pow_card_quotient_sub_one_lt {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (y : ℂ_[l]) (hy : y ∈ k.1) (hn : ‖y‖ = 1) :
    ‖y ^ Nat.card (NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)) - 1‖ < 1 := by
  have hy0 : y ≠ 0 := by rintro rfl; rw [norm_zero] at hn; exact zero_ne_one hn
  let u : NormOneUnits k := ⟨Units.mk0 y hy0, hy, hn⟩
  have h := pow_card_eq_one' (x := (QuotientGroup.mk u : NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)))
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
  have : ‖(((u ^ Nat.card (NormOneUnits k ⧸ (PadicComplexPrincipalUnits l).subgroupOf (NormOneUnits k)) : NormOneUnits k) : ℂ_[l]ˣ) : ℂ_[l]) - 1‖ < 1 := h
  simpa [u] using this
end PadicSections.G.PadicUnitGroups
