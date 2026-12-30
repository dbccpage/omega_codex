import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.TailBound
set_option autoImplicit false
open Filter Topology Complex
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.TwistedNonvanishingTowers₂

def Lam (θ Q : ℝ) (μ : Multiset ℂ) {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (G : ℂ → ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-(θ * Complex.I)) * ((Q : ℂ) ^ (y * Complex.I) * ComplexGammaProduct μ (y * Complex.I) *
    (∏ i, (1 - α i * (qq i : ℂ) ^ (-(y * Complex.I)))⁻¹) * G (y * Complex.I))

theorem gammaProduct_imaginary_ne_zero {μ : Multiset ℂ} {y : ℝ} (hy : ∀ m ∈ μ, y ≠ -m.im) : ComplexGammaProduct μ (y * I) ≠ 0 := by
  unfold ComplexGammaProduct
  intro h
  rw [Multiset.prod_eq_zero_iff] at h
  obtain ⟨m, hm, h0⟩ := Multiset.mem_map.1 h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · norm_num at h2
    · rw [Complex.cpow_eq_zero_iff] at h2
      have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      exact this h2.1
  · obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).1 h1
    have := congrArg Complex.im hn
    simp at this
    exact hy m hm (by linarith)

theorem cpow_real_I {Q : ℝ} (hQ : 0 < Q) (y : ℝ) :
    (Q : ℂ) ^ (y * I) = Complex.exp ((y * I) * Real.log Q) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hQ.ne'), ← Complex.ofReal_log hQ.le, mul_comm]

theorem lam_ratio {θ θ' Q Q' ϑ ϑ' : ℝ} (hQ : 0 < Q) (hQ' : 0 < Q') (μ : Multiset ℂ) {J J' : ℕ}
    {α : Fin J → ℂ} {qq : Fin J → ℕ} {α' : Fin J' → ℂ} {qq' : Fin J' → ℕ} (G G' : ℂ → ℂ) (y : ℝ)
    (hΓ : ComplexGammaProduct μ (y * I) ≠ 0)
    (hqq : ∀ i, 2 ≤ qq i) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (hϑ : 0 < ϑ)
    (hqq' : ∀ i, 2 ≤ qq' i) (hα' : ∀ i, ‖α' i‖ ≤ (qq' i : ℝ) ^ (-ϑ')) (hϑ' : 0 < ϑ') :
    Lam θ Q μ α qq G y / Lam θ' Q' μ α' qq' G' y =
      Complex.exp (-((θ - θ') * I) + (y * I) * (Real.log Q - Real.log Q') + lp α qq (y * I) - lp α' qq' (y * I)) *
        (G (y * I) / G' (y * I)) := by
  have hu : -ϑ / 2 ≤ (y * I).re := by simp; linarith
  have hu' : -ϑ' / 2 ≤ (y * I).re := by simp; linarith
  unfold Lam
  rw [← lp_exp hqq hα hϑ hu, ← lp_exp hqq' hα' hϑ' hu', cpow_real_I hQ, cpow_real_I hQ']
  set Γ := ComplexGammaProduct μ (y * I)
  have e : ∀ a b c a' b' c' g g' : ℂ, Complex.exp a * (Complex.exp b * Γ * Complex.exp c * g) /
      (Complex.exp a' * (Complex.exp b' * Γ * Complex.exp c' * g')) =
      Complex.exp (a - a' + (b - b') + (c - c')) * (g / g') := by
    intro a b c a' b' c' g g'
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub]
    field_simp
  rw [e]
  congr 1
  congr 1
  push_cast
  ring

end ArtinGaloisProofs.TowerRankinSelbergBounds
