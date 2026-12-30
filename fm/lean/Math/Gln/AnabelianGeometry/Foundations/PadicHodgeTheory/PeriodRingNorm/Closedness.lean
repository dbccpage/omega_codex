import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.TeichmullerBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1Cl2
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem integralSubringIsClosed_step (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (y : R)
    (hy : y ∈ closure (D.A : Set R)) : ∃ a ∈ D.A, ∃ z ∈ closure (D.A : Set R), y = a + D.al ϖ * z := by
  have hl : l.Prime := Fact.out
  have hU := D.uf.2.2.2
  have hw0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast D.uf.1.1)
  have hw1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  have hseq : ∀ n : ℕ, ∃ a ∈ D.A, ‖y - a‖ < ‖(ϖ : ℂ_[l])‖ ^ n := fun n => by
    obtain ⟨a, ha, h⟩ := Metric.mem_closure_iff.1 hy _ (pow_pos hw0 n)
    exact ⟨a, ha, by rwa [dist_eq_norm] at h⟩
  choose a ha hay using hseq
  let α : ℕ → D.A := fun n => ⟨a n, ha n⟩
  have hcau : ∀ N : ℕ, ∃ K, ∀ i ≥ K, ∀ j ≥ K,
      ‖sh ((D.pr (α i) - D.pr (α j) : O) : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N := by
    intro N
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 : ‖((α i - α j : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N := by
      show ‖a i - a j‖ ≤ _
      have e : a i - a j = (y - a j) + -(y - a i) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hay j).le.trans (pow_le_pow_of_le_one hw0.le hw1.le hj)
      · rw [norm_neg]; exact (hay i).le.trans (pow_le_pow_of_le_one hw0.le hw1.le hi)
    have h3 := norm_sh_le_pow_of_mem_span_pow D N _ ((D.idl (α i - α j) N).1 h1)
    rwa [map_sub] at h3
  obtain ⟨b, hb⟩ := exists_limit_of_cauchy_sh D te θ hB (fun i => D.pr (α i)) hcau
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hz : D.al ϖ * (D.al ϖ⁻¹ * (y - te b)) = y - te b := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hϖ, map_one, one_mul]
  refine ⟨te b, (te b).2, D.al ϖ⁻¹ * (y - te b), ?_, by rw [hz]; ring⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (mul_pos hε hw0) hw1
  obtain ⟨K, hK⟩ := hb (l ^ M)
  obtain ⟨i, hi⟩ : ∃ i, i = max K M := ⟨_, rfl⟩
  obtain ⟨γ, hγd⟩ : ∃ γ : O, γ = D.pr (α i) - b := ⟨_, rfl⟩
  have hγ : ‖sh γ‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (l ^ M) := by
    rw [hγd]; exact hK i (by omega)
  have hte := integralSubringIsClosed_teS D te θ hB γ M hγ
  have hpr : D.pr (α i - te b - te γ) = 0 := by
    rw [map_sub, map_sub, (hB.1 b).1, (hB.1 γ).1, hγd]; ring
  obtain ⟨c, hc, hce⟩ := (D.str.2.1 _).1 hpr
  refine ⟨c, hc, ?_⟩
  rw [dist_eq_norm]
  have hce' : a i - ((te b : D.A) : R) - ((te γ : D.A) : R) = D.al ϖ * c := hce
  have e : D.al ϖ * (D.al ϖ⁻¹ * (y - te b) - c) = (y - a i) + te γ := by
    rw [mul_sub, hz]; linear_combination hce'
  have hn : ‖D.al ϖ * (D.al ϖ⁻¹ * (y - te b) - c)‖ = ‖(ϖ : ℂ_[l])‖ * ‖D.al ϖ⁻¹ * (y - te b) - c‖ :=
    (D.nr _).1 ϖ
  have hbound : ‖(y - a i) + ((te γ : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ M := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (hay i).le.trans (pow_le_pow_of_le_one hw0.le hw1.le (by omega))
    · exact hte.trans (pow_le_pow_of_le_one hw0.le hw1.le (Nat.lt_pow_self hl.one_lt).le)
  rw [← e, hn] at hbound
  have h5 : ‖(ϖ : ℂ_[l])‖ * ‖D.al ϖ⁻¹ * (y - te b) - c‖ < ‖(ϖ : ℂ_[l])‖ * ε := by
    linarith [mul_comm ε ‖(ϖ : ℂ_[l])‖]
  exact lt_of_mul_lt_mul_left h5 hw0.le
end P1Cl2

theorem integralSubringIsClosed_holds : IntegralSubringIsClosed := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB
  have hw0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast D.uf.1.1)
  have hw1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  have hball : closure (D.A : Set R) ⊆ Metric.closedBall 0 1 :=
    closure_minimal (fun a ha => mem_closedBall_zero_iff.2 (periodRing_norm_integral_le_one D ⟨a, ha⟩)) Metric.isClosed_closedBall
  apply isClosed_of_closure_subset
  intro y hy
  choose! fa hfa fz hfz hyz using integralSubringIsClosed_step D te θ hB
  let zs : ℕ → R := fun n => Nat.rec y (fun _ z => fz z) n
  have hzs : ∀ n, zs n ∈ closure (D.A : Set R) := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih => exact hfz _ ih
  let as : ℕ → D.A := fun n => ⟨fa (zs n), hfa _ (hzs n)⟩
  have hsum : ∀ N, y = ∑ n ∈ Finset.range N, D.al ϖ ^ n * (as n : R) + D.al ϖ ^ N * zs N := by
    intro N
    induction N with
    | zero => simp [zs]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have e : zs N = fa (zs N) + D.al ϖ * zs (N + 1) := hyz _ (hzs N)
      have ea : ((as N : D.A) : R) = fa (zs N) := rfl
      rw [ea, pow_succ]
      linear_combination ih + D.al ϖ ^ N * e
  obtain ⟨s, hs⟩ := D.str.2.2 as
  obtain ⟨b0, hb0, hs0⟩ := hs 0
  have hsA : s ∈ D.A := by simp at hs0; rw [hs0]; exact hb0
  have hle : ∀ N : ℕ, ‖y - s‖ ≤ 2 * ‖(ϖ : ℂ_[l])‖ ^ N := by
    intro N
    obtain ⟨bN, hbN, hsN⟩ := hs N
    have e : y - s = D.al ϖ ^ N * (zs N - bN) := by linear_combination hsum N - hsN
    rw [e, integralSubringIsClosed_alN]
    have h1 : ‖zs N‖ ≤ 1 := mem_closedBall_zero_iff.1 (hball (hzs N))
    have h2 : ‖bN‖ ≤ 1 := periodRing_norm_integral_le_one D ⟨bN, hbN⟩
    have h3 : ‖zs N - bN‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    calc ‖(ϖ : ℂ_[l])‖ ^ N * ‖zs N - bN‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N * 2 := by gcongr
      _ = 2 * ‖(ϖ : ℂ_[l])‖ ^ N := mul_comm _ _
  have hlim : Tendsto (fun N : ℕ => 2 * ‖(ϖ : ℂ_[l])‖ ^ N) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hw1).const_mul 2
  have h0 : ‖y - s‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hle)
  have hys : y = s := sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  rw [hys]
  exact hsA
end PadicSections.G.LocalCurveModels
