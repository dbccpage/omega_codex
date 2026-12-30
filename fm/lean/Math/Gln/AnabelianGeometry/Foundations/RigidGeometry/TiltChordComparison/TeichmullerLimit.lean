import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.SinglePointClass
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section MM
variable {l : ℕ} [Fact l.Prime]

theorem add_pow_succ_sub_pow_eq_sum_choose (d b : ℂ_[l]) (q' : ℕ) : (d + b) ^ (q' + 1) - b ^ (q' + 1) =
    ∑ i ∈ Finset.range q', d ^ (i + 1) * b ^ (q' + 1 - (i + 1)) * ((q' + 1).choose (i + 1) : ℂ_[l]) + d ^ (q' + 1) := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp
  ring

theorem norm_pow_prime_pow_sub_le_max_mul (m : ℕ) {a b : ℂ_[l]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a ^ l ^ m - b ^ l ^ m‖ ≤ max ‖(l : ℂ_[l])‖ (‖a - b‖ ^ (l ^ m - 1)) * ‖a - b‖ := by
  have hp : l.Prime := Fact.out
  obtain ⟨q', hq'⟩ : ∃ q', l ^ m = q' + 1 := ⟨l ^ m - 1, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos m)).symm⟩
  have hd : ‖a - b‖ ≤ 1 := by rw [sub_eq_add_neg]; exact padicComplex_norm_add_le₂ ha (by rw [norm_neg]; exact hb)
  have e := add_pow_succ_sub_pow_eq_sum_choose (a - b) b q'
  rw [sub_add_cancel] at e
  rw [hq', e, show q' + 1 - 1 = q' by omega, max_mul_of_nonneg _ _ (norm_nonneg _)]
  refine padicComplex_norm_add_le₂ ?_ ?_
  · refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_).trans (le_max_left _ _)
    have hi' : i < q' := Finset.mem_range.1 hi
    obtain ⟨t, ht⟩ := hp.dvd_choose_pow (n := m) (k := i + 1) (by omega) (by omega)
    rw [hq'] at ht
    rw [ht, Nat.cast_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h3 := IsUltrametricDist.norm_natCast_le_one ℂ_[l] t
    have h4 : ‖a - b‖ ^ (i + 1) ≤ ‖a - b‖ := pow_le_of_le_one (norm_nonneg _) hd (by omega)
    have h5 : ‖b‖ ^ (q' + 1 - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
    calc ‖a - b‖ ^ (i + 1) * ‖b‖ ^ (q' + 1 - (i + 1)) * (‖(l : ℂ_[l])‖ * ‖(t : ℂ_[l])‖)
        ≤ ‖a - b‖ * 1 * (‖(l : ℂ_[l])‖ * 1) := by gcongr
      _ = ‖(l : ℂ_[l])‖ * ‖a - b‖ := by ring
  · rw [norm_pow, pow_succ]
    exact le_max_right _ _

theorem exists_teichmuller_limit (m : ℕ) (hm : 0 < m) {ρ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ ρ) (hρ : ρ < 1) {c : ℂ_[l]} (hc : ‖c‖ ≤ 1)
    (hcq : ‖c ^ l ^ m - c‖ ≤ ρ) : ∃ ζ : ℂ_[l], ζ ^ l ^ m = ζ ∧ ‖c - ζ‖ ≤ ρ := by
  have hp : l.Prime := Fact.out
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hl
  have hl1 : ‖(l : ℂ_[l])‖ < 1 := lt_of_le_of_lt hl hρ
  have hq2 : 2 ≤ l ^ m := le_trans hp.two_le (Nat.le_self_pow hm.ne' l)
  set κ := max ‖(l : ℂ_[l])‖ (ρ ^ (l ^ m - 1)) with hκ
  have hκ1 : κ < 1 := max_lt hl1 (pow_lt_one₀ hρ0 hρ (by omega))
  have hκ0 : 0 ≤ κ := le_max_of_le_left (norm_nonneg _)
  let u : ℕ → ℂ_[l] := fun n => c ^ (l ^ m) ^ n
  have hu1 : ∀ n, ‖u n‖ ≤ 1 := fun n => by simp only [u]; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
  have hus : ∀ n, u (n + 1) = u n ^ l ^ m := fun n => by simp only [u]; rw [pow_succ, pow_mul]
  have hb : ∀ n, ‖u (n + 1) - u n‖ ≤ ρ * κ ^ n := by
    intro n
    induction n with
    | zero => simp only [u, zero_add, pow_one, pow_zero, mul_one]; exact hcq
    | succ n ih =>
      have e : u (n + 1 + 1) - u (n + 1) = u (n + 1) ^ l ^ m - u n ^ l ^ m := by rw [← hus (n + 1), ← hus n]
      rw [e]
      refine (norm_pow_prime_pow_sub_le_max_mul m (hu1 _) (hu1 _)).trans ?_
      have h6 : ‖u (n + 1) - u n‖ ≤ ρ := ih.trans (mul_le_of_le_one_right hρ0 (pow_le_one₀ hκ0 hκ1.le))
      calc max ‖(l : ℂ_[l])‖ (‖u (n + 1) - u n‖ ^ (l ^ m - 1)) * ‖u (n + 1) - u n‖ ≤ κ * (ρ * κ ^ n) := by
            gcongr
            exact max_le_max le_rfl (pow_le_pow_left₀ (norm_nonneg _) h6 _)
        _ = ρ * κ ^ (n + 1) := by ring
  have hcs : CauchySeq u := cauchySeq_of_le_geometric κ ρ hκ1 fun n => by rw [dist_eq_norm, norm_sub_rev]; exact hb n
  obtain ⟨ζ, hζ⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨ζ, ?_, ?_⟩
  · have h7 : Tendsto (fun n => u (n + 1)) atTop (𝓝 ζ) := hζ.comp (tendsto_add_atTop_nat 1)
    have h8 : Tendsto (fun n => u n ^ l ^ m) atTop (𝓝 (ζ ^ l ^ m)) := hζ.pow _
    exact tendsto_nhds_unique (h8.congr fun n => (hus n).symm) h7
  · have h9 : ∀ n, ‖c - u n‖ ≤ ρ := by
      intro n
      induction n with
      | zero => simp [u, hρ0]
      | succ n ih =>
        have e : c - u (n + 1) = (c - u n) + -(u (n + 1) - u n) := by ring
        rw [e]
        exact padicComplex_norm_add_le₂ ih (by rw [norm_neg]; exact (hb n).trans (mul_le_of_le_one_right hρ0 (pow_le_one₀ hκ0 hκ1.le)))
    exact le_of_tendsto' ((tendsto_const_nhds.sub hζ).norm) h9
end MM

end PadicSections.G.LocalCurveModels
