import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.TiltUltrametric
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1Cd
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem exists_teichmuller_sub_eq_add_uniformiser_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (x y : O) :
    ∃ w : D.A, ((te x : D.A) : R) - te y = te (x - y) + D.al ϖ * w := by
  have h0 : D.pr (te x - te y - te (x - y)) = 0 := by
    rw [map_sub, map_sub, (hB.1 x).1, (hB.1 y).1, (hB.1 (x - y)).1]; ring
  obtain ⟨w, hw, e⟩ := (D.str.2.1 _).1 h0
  refine ⟨⟨w, hw⟩, ?_⟩
  have e' : ((te x : D.A) : R) - te y - te (x - y) = D.al ϖ * w := by simpa using e
  linear_combination e'

theorem norm_sharp_sub_sharp_le_of_norm_sharp_sub_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (x y : O)
    (h : ‖sh ((x - y : O) : B)‖ ≤ ‖(ϖ : ℂ_[l])‖) : ‖sh x - sh y‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  obtain ⟨w, hw⟩ := exists_teichmuller_sub_eq_add_uniformiser_mul D te θ hB x y
  have e : sh x - sh y = θ (te (x - y)) + (ϖ : ℂ_[l]) * θ w := by
    rw [← (hB.1 x).2, ← (hB.1 y).2, ← map_sub, hw, map_add, map_mul, hB.2.1]
  rw [e]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · exact (hB.2.2 _).trans (norm_teichmuller_le_of_norm_sharp_le D te θ hB _ h)
  · rw [norm_mul]
    calc ‖(ϖ : ℂ_[l])‖ * ‖θ w‖ ≤ ‖(ϖ : ℂ_[l])‖ * 1 := by
          gcongr; exact (hB.2.2 _).trans (periodRing_norm_integral_le_one D w)
      _ = _ := mul_one _

theorem norm_sharp_sub_le_max (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (x y : O) :
    ‖sh ((x - y : O) : B)‖ ≤ max ‖sh x - sh y‖ ‖(ϖ : ℂ_[l])‖ := by
  obtain ⟨w, hw⟩ := exists_teichmuller_sub_eq_add_uniformiser_mul D te θ hB x y
  have e0 : ((te (x - y) : D.A) : R) = te x - te y - D.al ϖ * w := by rw [hw]; ring
  have e : sh ((x - y : O) : B) = (sh x - sh y) - (ϖ : ℂ_[l]) * θ w := by
    rw [← (hB.1 (x - y)).2, e0, map_sub, map_sub, map_mul, hB.2.1, (hB.1 x).2, (hB.1 y).2]
  rw [e, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le_max le_rfl
  rw [norm_neg, norm_mul]
  calc ‖(ϖ : ℂ_[l])‖ * ‖θ w‖ ≤ ‖(ϖ : ℂ_[l])‖ * 1 := by
        gcongr; exact (hB.2.2 _).trans (periodRing_norm_integral_le_one D w)
    _ = _ := mul_one _
end P1Cd

theorem norm_pow_prime_sub_pow_prime_le {l : ℕ} [Fact l.Prime] {α β : ℂ_[l]} (hβ : ‖β‖ ≤ 1) {w : ℝ} (hw1 : w ≤ 1)
    (hlw : ‖((l : ℕ) : ℂ_[l])‖ ≤ w) (hd : ‖α - β‖ ≤ w) : ‖α ^ l - β ^ l‖ ≤ w * ‖α - β‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, α = d + β := ⟨α - β, by ring⟩
  rw [add_sub_cancel_right] at hd ⊢
  have hl2 := (Fact.out : l.Prime).two_le
  have hw0 : 0 ≤ w := (norm_nonneg _).trans hlw
  have key : ∀ i ∈ Finset.range l,
      ‖d ^ (i + 1) * β ^ (l - (i + 1)) * (l.choose (i + 1) : ℂ_[l])‖ ≤ w * ‖d‖ := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hd1 : ‖d‖ ≤ 1 := hd.trans hw1
    have hb : ‖β‖ ^ (l - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hβ
    rcases Nat.lt_or_ge (i + 1) l with hlt | hge
    · have hc : ‖((l.choose (i + 1) : ℕ) : ℂ_[l])‖ ≤ w := by
        obtain ⟨m, hm⟩ := (Fact.out : l.Prime).dvd_choose_self (by omega) hlt
        rw [hm, Nat.cast_mul, norm_mul]
        calc ‖((l : ℕ) : ℂ_[l])‖ * ‖((m : ℕ) : ℂ_[l])‖ ≤ w * 1 := by
              exact mul_le_mul hlw (IsUltrametricDist.norm_natCast_le_one ℂ_[l] m) (norm_nonneg _) hw0
          _ = w := mul_one w
      have hdi : ‖d‖ ^ (i + 1) ≤ ‖d‖ := pow_le_of_le_one (norm_nonneg _) hd1 (by omega)
      calc ‖d‖ ^ (i + 1) * ‖β‖ ^ (l - (i + 1)) * ‖((l.choose (i + 1) : ℕ) : ℂ_[l])‖ ≤ ‖d‖ * 1 * w := by
            gcongr
        _ = w * ‖d‖ := by ring
    · have hi' : i + 1 = l := by omega
      rw [hi', Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, norm_one, mul_one, mul_one]
      calc ‖d‖ ^ l = ‖d‖ * ‖d‖ ^ (l - 1) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ ‖d‖ * w := by
            gcongr; exact (pow_le_of_le_one (norm_nonneg _) hd1 (by omega)).trans hd
        _ = w * ‖d‖ := mul_comm _ _
  have e : (d + β) ^ l - β ^ l =
      ∑ i ∈ Finset.range l, d ^ (i + 1) * β ^ (l - (i + 1)) * (l.choose (i + 1) : ℂ_[l]) := by
    rw [add_pow, Finset.sum_range_succ']; simp
  rw [e]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hw0 (norm_nonneg _)) key

theorem norm_pow_prime_pow_sub_le {l : ℕ} [Fact l.Prime] {α β : ℂ_[l]} (hβ : ‖β‖ ≤ 1) {w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (hlw : ‖((l : ℕ) : ℂ_[l])‖ ≤ w) (hd : ‖α - β‖ ≤ w) (m : ℕ) :
    ‖α ^ (l ^ m) - β ^ (l ^ m)‖ ≤ w ^ (m + 1) := by
  induction m with
  | zero => simpa using hd
  | succ m ih =>
    have hb' : ‖β ^ (l ^ m)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hβ
    have hd' : ‖α ^ (l ^ m) - β ^ (l ^ m)‖ ≤ w := ih.trans (pow_le_of_le_one hw0 hw1 (by omega))
    have h := norm_pow_prime_sub_pow_prime_le hb' hw1 hlw hd'
    rw [← pow_mul, ← pow_mul, ← pow_succ] at h
    calc _ ≤ w * ‖α ^ (l ^ m) - β ^ (l ^ m)‖ := h
      _ ≤ w * w ^ (m + 1) := by gcongr
      _ = w ^ (m + 1 + 1) := by ring
end PadicSections.G.LocalCurveModels
