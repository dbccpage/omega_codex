import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.DegreeLowering
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.BinomialNorm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.InductionConstant
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem norm_sub_le_mul_of_ultrametric {l : ℕ} [Fact l.Prime] (x y w : ℂ_[l]) (B c : ℝ) (hc : 1 ≤ c) (hB : 0 ≤ B)
    (hxy : ‖x - y‖ ≤ B) (hyw : ‖y - w‖ ≤ c * B) : ‖x - w‖ ≤ c * B := by
  rw [show x - w = (x - y) + (y - w) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hxy.trans (le_mul_of_one_le_left hB hc)) hyw)

theorem ax_lemma_degree_bound (hG0 : G0) {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] ℂ_[l])
    (hK : Algebra.IsAlgebraic ℚ_[l] K) (d : ℕ) : ∀ x : ℂ_[l], IsIntegral K x → (minpoly K x).natDegree = d →
    ∀ Δ : ℝ, 0 < Δ → (∀ σ : Au l, Iso σ → (∀ a ∈ K, σ a = a) → ‖σ x - x‖ ≤ Δ) →
    ∃ w ∈ K, ‖x - w‖ ≤ AxDegreeConstant l d * Δ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro x hx hd Δ hΔ hH
  have hl := prime_cast_real_pos (l := l)
  have hl1 := one_le_cast_prime (l := l)
  have hC1 := one_le_axDegreeConstant (l := l) d
  have hdpos : 0 < d := hd ▸ minpoly.natDegree_pos hx
  by_cases hd1 : d = 1
  · have hdeg : (minpoly K x).degree = 1 := by
      rw [degree_eq_natDegree (minpoly.ne_zero hx), hd, hd1]; rfl
    obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K x hdeg
    refine ⟨x, ?_, ?_⟩
    · rw [← ha]; exact a.2
    · rw [sub_self, norm_zero]; positivity
  obtain ⟨e, d1, hnd, hdec⟩ := Nat.exists_eq_pow_mul_and_not_dvd hdpos.ne' l (Fact.out : l.Prime).one_lt.ne'
  have hd10 : d1 ≠ 0 := by rintro rfl; simp at hdec; omega
  have hq0 : ∀ k, 0 < l ^ k := fun k => pow_pos (Fact.out : l.Prime).pos k
  by_cases h1 : d1 = 1
  · subst h1
    rw [mul_one] at hdec
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := by
      rcases e with _ | e
      · simp at hdec; omega
      · exact ⟨e, rfl⟩
    have hlt : l ^ f < l ^ (f + 1) := Nat.pow_lt_pow_right (Fact.out : l.Prime).one_lt (by omega)
    have hqd : l ^ f < (minpoly K x).natDegree := by rw [hd, hdec]; exact hlt
    have hm0 : l ^ (f + 1) - l ^ f ≠ 0 := by omega
    have hlm : 1 ≤ (l : ℝ) ^ (((l ^ (f + 1) - l ^ f : ℕ) : ℝ))⁻¹ := Real.one_le_rpow hl1 (by positivity)
    have hΔB : Δ ≤ Δ * (l : ℝ) ^ (((l ^ (f + 1) - l ^ f : ℕ) : ℝ))⁻¹ := le_mul_of_one_le_right hΔ.le hlm
    have hB0 : 0 ≤ Δ * (l : ℝ) ^ (((l ^ (f + 1) - l ^ f : ℕ) : ℝ))⁻¹ := hΔ.le.trans hΔB
    have hcond : Δ ^ ((minpoly K x).natDegree - l ^ f) ≤
        ‖(((minpoly K x).natDegree.choose (l ^ f) : ℕ) : ℂ_[l])‖ *
          (Δ * (l : ℝ) ^ (((l ^ (f + 1) - l ^ f : ℕ) : ℝ))⁻¹) ^ ((minpoly K x).natDegree - l ^ f) := by
      rw [hd, hdec, norm_choose_prime_pow_succ_eq_inv, mul_pow, Real.rpow_inv_natCast_pow hl.le hm0,
        mul_comm (Δ ^ _), ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
    obtain ⟨y, hyint, hydeg, hxy, hHy⟩ := exists_lower_degree_approximation hG0 K hK x hx (l ^ f) (hq0 f) hqd Δ _ hΔ.le hB0 hH hcond
    rw [max_eq_right hΔB] at hHy
    have hdy : (minpoly K y).natDegree < d := by have := hq0 f; rw [hd] at hydeg; omega
    obtain ⟨w, hw, hyw⟩ := ih _ hdy y hyint rfl _ (lt_of_lt_of_le hΔ hΔB) hHy
    refine ⟨w, hw, ?_⟩
    have hj := norm_sub_le_mul_of_ultrametric x y w _ _ (one_le_axDegreeConstant (l := l) _) hB0 hxy hyw
    refine hj.trans ?_
    have hps := rpow_mul_axDegreeConstant_le (l := l) f (minpoly K y).natDegree (by rw [← hdec]; exact hdy)
    rw [show AxDegreeConstant l (l ^ (f + 1)) = AxDegreeConstant l d by rw [hdec]] at hps
    calc AxDegreeConstant l (minpoly K y).natDegree * (Δ * (l : ℝ) ^ (((l ^ (f + 1) - l ^ f : ℕ) : ℝ))⁻¹)
        = ((l : ℝ) ^ (((l ^ (f + 1) - l ^ f : ℕ) : ℝ))⁻¹ * AxDegreeConstant l (minpoly K y).natDegree) * Δ := by ring
      _ ≤ AxDegreeConstant l d * Δ := mul_le_mul_of_nonneg_right hps hΔ.le
  · have hd12 : 2 ≤ d1 := by omega
    have hqd : l ^ e < (minpoly K x).natDegree := by
      rw [hd, hdec]
      have := hq0 e
      nlinarith
    have hcond : Δ ^ ((minpoly K x).natDegree - l ^ e) ≤
        ‖(((minpoly K x).natDegree.choose (l ^ e) : ℕ) : ℂ_[l])‖ * Δ ^ ((minpoly K x).natDegree - l ^ e) := by
      rw [hd, hdec, norm_choose_prime_pow_mul_eq_one e d1 hnd, one_mul]
    obtain ⟨y, hyint, hydeg, hxy, hHy⟩ := exists_lower_degree_approximation hG0 K hK x hx (l ^ e) (hq0 e) hqd Δ Δ hΔ.le hΔ.le hH hcond
    rw [max_self] at hHy
    have hdy : (minpoly K y).natDegree < d := by have := hq0 e; rw [hd] at hydeg; omega
    obtain ⟨w, hw, hyw⟩ := ih _ hdy y hyint rfl Δ hΔ hHy
    refine ⟨w, hw, ?_⟩
    have hj := norm_sub_le_mul_of_ultrametric x y w Δ _ (one_le_axDegreeConstant (l := l) _) hΔ.le hxy hyw
    exact hj.trans (mul_le_mul_of_nonneg_right (axDegreeConstant_mono hdy.le) hΔ.le)

end PadicSections.G.SectionDatumSenTheory
