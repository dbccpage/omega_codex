import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltAlgebraicallyClosed.SharpContinuity
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.TiltAlgebraicClosedness
open PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C] [IsUltrametricDist C]
variable {B : Type} [Field B] [CharP B l] {O : ValuationSubring B} {sh : B →*₀ C} {θ : WittVector l O →+* C}

theorem small (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, ((l : ℝ)⁻¹) ^ l ^ n ≤ ε ∧ ((l : ℝ) ^ (n + 1))⁻¹ ≤ ε := by
  have l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ l1)
  refine ⟨n, ?_, ?_⟩
  · exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ l1.le)
      (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le).trans hn.le
  · rw [← inv_pow]
    exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ l1.le) (Nat.le_succ n)).trans hn.le

theorem perfectRing_tilt (hT : IsTiltOf O sh θ) : PerfectRing B l :=
  PerfectRing.ofSurjective B l fun y => by
    obtain ⟨x, hx⟩ := hT.perf.2 y
    exact ⟨x, by rw [frobenius_def]; exact hx⟩

theorem exists_tilt_limit_of_cauchy (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) [CompleteSpace C] (x : ℕ → B)
    (hx : ∀ k, ‖sh (x k)‖ ≤ 1)
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ j ≥ N, ∀ k ≥ N, ‖sh (x j - x k)‖ ≤ ε) :
    ∃ a, ‖sh a‖ ≤ 1 ∧ ∀ ε > (0 : ℝ), ∃ N, ∀ k ≥ N, ‖sh (a - x k)‖ ≤ ε := by
  letI := perfectRing_tilt hT
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  let ρ : ℕ → B → B := fun n y => (frobeniusEquiv B l).symm^[n] y
  have ρs : ∀ n y, ρ (n + 1) y ^ l = ρ n y := fun n y => by
    simp only [ρ]
    rw [Function.iterate_succ_apply', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  have ρp : ∀ n y, ρ n y ^ l ^ n = y := by
    intro n y
    induction n with
    | zero => simp [ρ]
    | succ n ih => rw [pow_succ', pow_mul, ρs, ih]
  have ρn : ∀ n k, ‖sh (ρ n (x k))‖ ≤ 1 := fun n k =>
    (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n hl0)).1
      ((norm_root (sh := sh) n (ρp n (x k))).trans_le (hx k))
  have hcs : ∀ n, CauchySeq fun k => sh (ρ n (x k)) := fun n => by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, -, hm⟩ := small (l := l) (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := hc (((l : ℝ)⁻¹) ^ l ^ (m + n)) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hd' : (ρ n (x k) - ρ n (x N)) ^ l ^ n = x k - x N := by rw [sub_pow_char_pow, ρp, ρp]
    have h1 : ‖sh (ρ n (x k) - ρ n (x N))‖ ≤ ((l : ℝ)⁻¹) ^ l ^ m := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (pow_ne_zero n hl0)).1 ?_
      rw [norm_root (sh := sh) n hd', ← pow_mul, ← pow_add]
      exact hN k hk N le_rfl
    have := cts hT hl (ρn n k) (ρn n N) m h1
    linarith
  choose ξ hξ using fun n => cauchySeq_tendsto_of_complete (hcs n)
  have hξc : ∀ n, ξ (n + 1) ^ l = ξ n := fun n => by
    have h1 : Tendsto (fun k => sh (ρ (n + 1) (x k)) ^ l) atTop (𝓝 (ξ (n + 1) ^ l)) := (hξ (n + 1)).pow l
    have h2 : (fun k => sh (ρ (n + 1) (x k)) ^ l) = fun k => sh (ρ n (x k)) := by
      funext k; rw [← map_pow, ρs]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hξ n)
  obtain ⟨a, ha, -⟩ := hT.sys ξ hξc
  have hρa : ∀ n, sh (ρ n a) = ξ n := fun n => ha n _ (ρp n a)
  have ha1 : ‖sh a‖ ≤ 1 := by
    have : sh a = ξ 0 := by simpa [ρ] using hρa 0
    rw [this]
    exact le_of_tendsto' ((continuous_norm.tendsto _).comp (hξ 0)) fun k => by simpa [ρ] using hx k
  refine ⟨a, ha1, fun ε hε => ?_⟩
  obtain ⟨n, hn, -⟩ := small (l := l) ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hξ n) (l : ℝ)⁻¹ (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h1 : ‖sh (ρ n a) - sh (ρ n (x k))‖ ≤ (l : ℝ)⁻¹ := by
    rw [hρa, ← norm_neg, neg_sub, ← dist_eq_norm]; exact (hN k hk).le
  exact (norm_sharp_sub_le_of_roots hT hl n (ρp n a) (ρp n (x k)) ha1 (hx k) h1).trans hn

end PadicSections.G.TiltAlgebraicClosedness
