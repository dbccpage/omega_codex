import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.MonomialBounds

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} {Ξ : Finset (Fin h → ℤ_[p])}

theorem fn_tsum_le {ι : Type*} {x : ι → CC} (hs : Summable x) {C : ℝ} (hC : 0 ≤ C) (hx : ∀ d, ‖x d‖ ≤ C) :
    ‖∑' d, x d‖ ≤ C := by
  have ht : Tendsto (fun s : Finset ι => ∑ b ∈ s, x b) atTop (𝓝 (∑' d, x d)) := by
    have := hs.hasSum; unfold HasSum at this; rwa [SummationFilter.unconditional_filter] at this
  exact le_of_tendsto' ht.norm fun s => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => hx d

def coeffwiseTsumSeries (c : (Fin h →₀ ℕ) → CC) (R : (Fin h →₀ ℕ) → (Fin h → ℤ_[p]) → PowerSeries CC)
    (ξ : Fin h → ℤ_[p]) : PowerSeries CC :=
  PowerSeries.mk fun n => ∑' d, c d * PowerSeries.coeff n (R d ξ)

theorem coeff_coeffwiseTsumSeries (c : (Fin h →₀ ℕ) → CC) (R : (Fin h →₀ ℕ) → (Fin h → ℤ_[p]) → PowerSeries CC)
    (ξ : Fin h → ℤ_[p]) (n : ℕ) :
    PowerSeries.coeff n (coeffwiseTsumSeries c R ξ) = ∑' d, c d * PowerSeries.coeff n (R d ξ) := PowerSeries.coeff_mk _ _

theorem coeff_sum_mul_mk_tsum {ι : Type*} (T : Finset ι) (E : ι → PowerSeries CC) (c : (Fin h →₀ ℕ) → CC)
    (R : (Fin h →₀ ℕ) → ι → PowerSeries CC) (M : (Fin h →₀ ℕ) → PowerSeries CC)
    (hR : ∀ d, M d = ∑ ξ ∈ T, E ξ * R d ξ)
    (hsum : ∀ ξ ∈ T, ∀ n, Summable (fun d => c d * PowerSeries.coeff n (R d ξ))) (n : ℕ) :
    PowerSeries.coeff n (∑ ξ ∈ T, E ξ * PowerSeries.mk fun m => ∑' d, c d * PowerSeries.coeff m (R d ξ)) =
      ∑' d, c d * PowerSeries.coeff n (M d) := by
  have e2 : ∀ d, c d * PowerSeries.coeff n (M d) = ∑ ξ ∈ T, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff q.1 (E ξ) * (c d * PowerSeries.coeff q.2 (R d ξ)) := by
    intro d
    rw [hR d, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hs1 : ∀ ξ ∈ T, HasSum (fun d => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff q.1 (E ξ) * (c d * PowerSeries.coeff q.2 (R d ξ)))
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff q.1 (E ξ) * ∑' d, c d * PowerSeries.coeff q.2 (R d ξ)) := fun ξ hξ =>
    hasSum_sum (f := fun (q : ℕ × ℕ) d => PowerSeries.coeff q.1 (E ξ) * (c d * PowerSeries.coeff q.2 (R d ξ)))
      fun q _ => (hsum ξ hξ q.2).hasSum.mul_left (PowerSeries.coeff q.1 (E ξ))
  have hs3 := (hasSum_sum hs1).tsum_eq
  refine Eq.trans ?_ (hs3.symm.trans (tsum_congr e2).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun q _ => by rw [PowerSeries.coeff_mk]

theorem fn_series [CompleteSpace CC] (S : fn_Set io β r Ξ) (c : (Fin h →₀ ℕ) → CC) (b : (Fin h →₀ ℕ) → ℝ)
    (hb : ∀ d, hasBoundedRep β r Ξ (fn_M β d) (b d))
    (hlim : Tendsto (fun d => ‖c d‖ * b d) cofinite (𝓝 0)) {B : ℝ} (hB : 0 ≤ B) (hcB : ∀ d, ‖c d‖ * b d ≤ B)
    (F : PowerSeries CC) (hF : ∀ n, PowerSeries.coeff n F = ∑ᶠ d, c d * PowerSeries.coeff n (fn_M β d)) :
    ∃ G, Rep β r F Ξ G ∧ (∀ ξ ∈ Ξ, fn_Bd r B (G ξ)) ∧
      ∃ R : (Fin h →₀ ℕ) → (Fin h → ℤ_[p]) → PowerSeries CC, (∀ d, Rep β r (fn_M β d) Ξ (R d)) ∧
        ∀ ξ ∈ Ξ, HasSum (fun d => c d * PowerSeries.coeff 0 (R d ξ)) (PowerSeries.coeff 0 (G ξ)) := by
  classical
  choose R hR hRb using hb
  have hr := S.hr
  have hterm : ∀ ξ ∈ Ξ, ∀ n d, ‖c d * PowerSeries.coeff n (R d ξ)‖ * r ^ n ≤ ‖c d‖ * b d := by
    intro ξ hξ n d
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hRb d ξ hξ n) (norm_nonneg _)
  have hterm' : ∀ ξ ∈ Ξ, ∀ n d, ‖c d * PowerSeries.coeff n (R d ξ)‖ ≤ ‖c d‖ * b d / r ^ n := fun ξ hξ n d =>
    (le_div_iff₀ (pow_pos hr n)).mpr (hterm ξ hξ n d)
  have hsum : ∀ ξ ∈ Ξ, ∀ n, Summable (fun d => c d * PowerSeries.coeff n (R d ξ)) := by
    intro ξ hξ n
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have := hlim.div_const (r ^ n)
    rw [zero_div] at this
    exact squeeze_zero_norm (hterm' ξ hξ n) this
  set G := coeffwiseTsumSeries c R with hGdef
  have hGb : ∀ ξ ∈ Ξ, ∀ n {e : ℝ}, 0 ≤ e → (∀ d, ‖c d * PowerSeries.coeff n (R d ξ)‖ * r ^ n ≤ e) →
      ‖PowerSeries.coeff n (G ξ)‖ * r ^ n ≤ e := by
    intro ξ hξ n e he hd
    rw [hGdef, coeff_coeffwiseTsumSeries, ← le_div_iff₀ (pow_pos hr n)]
    exact fn_tsum_le (hsum ξ hξ n) (by positivity) fun d => (le_div_iff₀ (pow_pos hr n)).mpr (hd d)
  refine ⟨G, ⟨?_, fun ξ hξ => ?_⟩, fun ξ hξ n => hGb ξ hξ n hB fun d => (hterm ξ hξ n d).trans (hcB d),
    R, hR, fun ξ hξ => by rw [hGdef, coeff_coeffwiseTsumSeries]; exact (hsum ξ hξ 0).hasSum⟩
  · ext n
    rw [hF, hGdef]
    simp only [coeffwiseTsumSeries]
    rw [coeff_sum_mul_mk_tsum Ξ (fun ξ => es (β ξ)) c R (fn_M β) (fun d => (hR d).1) hsum n, tsum_eq_finsum]
    refine (Finsupp.finite_of_degree_le n).subset fun d hd => ?_
    by_contra hn
    apply hd
    show c d * PowerSeries.coeff n (fn_M β d) = 0
    rw [fn_M_coeff β d n (by simpa using hn), mul_zero]
  · refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hfin : {d | ¬ (‖c d‖ * b d < ε / 2)}.Finite :=
      Filter.eventually_cofinite.mp (hlim.eventually (gt_mem_nhds (by positivity)))
    have hev : ∀ᶠ n in atTop, ∀ d ∈ {d | ¬ (‖c d‖ * b d < ε / 2)},
        ‖c d‖ * (‖PowerSeries.coeff n (R d ξ)‖ * r ^ n) < ε / 2 := by
      refine (Filter.eventually_all_finite hfin).mpr fun d _ => ?_
      have := ((hR d).2 ξ hξ).const_mul ‖c d‖
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_lt (hGb ξ hξ n (e := ε / 2) (by positivity) fun d => ?_) (by linarith)
    rw [norm_mul, mul_assoc]
    by_cases hd : ‖c d‖ * b d < ε / 2
    · exact (mul_le_mul_of_nonneg_left (hRb d ξ hξ n) (norm_nonneg _)).trans hd.le
    · exact (hN n hn d hd).le
end
end AbsoluteGrothendieck.W71.Fn
