import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.ReducedExpansion
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace ReductionExpansionOrder
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem ord (hM1 : M1) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) (D : ℤ)
    (hD : (X.w j).2.1.valuation (M.red (X.w j).1 M.t⁻¹) = (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) ^ D) :
    1 ≤ D ∧ (∀ n : ℕ, (n : ℤ) < D → ‖X.e M.t⁻¹ j n‖ < 1) ∧ ‖X.e M.t⁻¹ j D.toNat‖ = 1 := by
  obtain ⟨-, -, polarization_condition, hj⟩ := X.pl
  obtain ⟨-, -, hU, -⟩ := hj j
  have hpole : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (polarization_condition (X.w j)).2 ⟨j, rfl⟩
  obtain ⟨c, hcO, hcj, hex⟩ := expand hM1 X j
  have hπ0 : (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) ≠ 0 := Voc_unif_ne_zero _ hU
  have hπ1 : (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) < 1 := hU.1
  have hlt : (X.w j).2.1.valuation (M.red (X.w j).1 M.t⁻¹) < 1 := by
    rw [ModelPlaceValues.red_inv_t, ModelPlaceValues.vlt]
    right
    refine ⟨?_, by rw [inv_inv]; exact hpole⟩
    rcases (X.w j).2.1.mem_or_inv_mem (M.red (X.w j).1 M.t) with h | h
    · exact absurd h hpole
    · exact h
  have hD1 : 0 < D := by
    rw [hD] at hlt
    exact ((LtL_D1_PtA.zpow_le_one_lt_one_eq_self_iff hπ0 hπ1 D).2.1).1 hlt
  obtain ⟨D', rfl⟩ := Int.eq_ofNat_of_zero_le hD1.le
  rw [zpow_natCast] at hD
  have hcoef : ∀ n : ℕ, ‖X.e M.t⁻¹ j n‖ < 1 ↔ b.r ⟨c n, hcO n⟩ = 0 := fun n => by
    have h := PowerSeriesOnDisc.r_zero_iff (b := b) ⟨c n, hcO n⟩
    rw [← hcj n]; exact h.symm
  have hlow : ∀ n < D', b.r ⟨c n, hcO n⟩ = 0 := by
    obtain ⟨q, hq, he⟩ := hex D'
    have h := (PowerSeriesOnDisc.poly_low (X.w j).2 hU D' (fun n => b.r ⟨c n, hcO n⟩) q hq).1
    beta_reduce at h
    rw [← he, hD] at h
    exact h le_rfl
  have htop : b.r ⟨c D', hcO D'⟩ ≠ 0 := by
    intro h0
    obtain ⟨q, hq, he⟩ := hex (D' + 1)
    have h := (PowerSeriesOnDisc.poly_low (X.w j).2 hU (D' + 1) (fun n => b.r ⟨c n, hcO n⟩) q hq).2
    beta_reduce at h
    rw [← he, hD] at h
    have h2 := h (fun n hn => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h' | h'
      · exact hlow n h'
      · subst h'; exact h0)
    rw [pow_succ] at h2
    have hp0 : (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) ^ D' ≠ 0 := pow_ne_zero _ hπ0
    have h3 : (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) ^ D' * 1 ≤
        (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) ^ D' * (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) := by
      rw [mul_one]; exact h2
    exact absurd hπ1 (not_lt.2 ((mul_le_mul_iff_right₀ (zero_lt_iff.2 hp0)).1 h3))
  refine ⟨by omega, fun n hn => (hcoef n).2 (hlow n (by omega)), ?_⟩
  rw [Int.toNat_natCast]
  have hle1 : ‖X.e M.t⁻¹ j D'‖ ≤ 1 := by rw [← hcj]; exact (b.ok.2.2.1 _).1 (hcO D')
  exact le_antisymm hle1 (not_lt.1 (fun h => htop ((hcoef D').1 h)))

theorem ord_eq (hM1 : M1) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) (D : ℤ)
    (hD : (X.w j).2.1.valuation (M.red (X.w j).1 M.t⁻¹) = (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) ^ D) :
    (DiscOrderInverseParameter X j : ℤ) = D ∧ 1 ≤ DiscOrderInverseParameter X j ∧ (∀ n : ℕ, n < DiscOrderInverseParameter X j → ‖X.e M.t⁻¹ j n‖ < 1) ∧
      ‖X.e M.t⁻¹ j (DiscOrderInverseParameter X j)‖ = 1 := by
  obtain ⟨h1, h2, h3⟩ := ord hM1 X j D hD
  have hset : DiscOrderInverseParameter X j = D.toNat := by
    unfold DiscOrderInverseParameter
    apply le_antisymm (Nat.sInf_le h3)
    refine le_csInf ⟨D.toNat, h3⟩ (fun m hm => ?_)
    by_contra hlt
    push Not at hlt
    have h4 := h2 m (by omega)
    rw [Set.mem_ofPred_eq] at hm
    rw [hm] at h4
    exact lt_irrefl _ h4
  rw [hset]
  exact ⟨by omega, by omega, fun n hn => h2 n (by omega), h3⟩
end ReductionExpansionOrder
end PadicSections.G.LocalCurveModels
