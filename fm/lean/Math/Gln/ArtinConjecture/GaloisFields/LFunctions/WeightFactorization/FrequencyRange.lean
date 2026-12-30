import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.Frequencies
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section sums
variable {B : Base} {h : ℕ}

def TotalZFrequency (μ : (B.P × ElementaryTermShape h × Fin 3) →₀ ℕ) : ℝ := ∑ k, μ.sum fun e m => (m : ℝ) * (fr e).2.1 k
def TotalAlphaFrequency (μ : (B.P × ElementaryTermShape h × Fin 3) →₀ ℕ) : ℝ := μ.sum fun e m => (m : ℝ) * (fr e).2.2
def TotalRhoFrequency (μ : (B.P × ElementaryTermShape h × Fin 3) →₀ ℕ) : ℝ := μ.sum fun e m => (m : ℝ) * (fr e).1

theorem totalZFrequency_eq_sum (μ : (B.P × ElementaryTermShape h × Fin 3) →₀ ℕ) : TotalZFrequency μ = μ.sum fun e m => (m : ℝ) * ∑ k, (fr e).2.1 k := by
  simp only [TotalZFrequency, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem totalRhoFrequency_add_totalZFrequency_bounds (μ : (B.P × ElementaryTermShape h × Fin 3) →₀ ℕ) (hL : ∀ p : B.P, 0 ≤ Real.log (nm p))
    (hok : ∀ e ∈ μ.support, okE e) : 0 ≤ TotalRhoFrequency μ + TotalZFrequency μ ∧ TotalRhoFrequency μ + TotalZFrequency μ ≤ 2 * TotalAlphaFrequency μ := by
  rw [totalZFrequency_eq_sum]
  simp only [TotalRhoFrequency, TotalAlphaFrequency, Finsupp.sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · refine Finset.sum_nonneg fun e he => ?_
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_nonneg (Nat.cast_nonneg _) (elementaryTerm_frequency_bounds e (hL _) (hok e he)).1
  · refine Finset.sum_le_sum fun e he => ?_
    rw [← Finset.mul_sum, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (elementaryTerm_frequency_bounds e (hL _) (hok e he)).2.1 (Nat.cast_nonneg _)

theorem count_mu (μ : (B.P × ElementaryTermShape h × Fin 3) →₀ ℕ) (hL : ∀ p : B.P, Real.log 2 ≤ Real.log (nm p))
    (hok : ∀ e ∈ μ.support, okE e) : Real.log 2 * (μ.support.sum fun e => (μ e : ℝ)) ≤ TotalZFrequency μ + TotalAlphaFrequency μ := by
  rw [totalZFrequency_eq_sum]
  simp only [TotalAlphaFrequency, Finsupp.sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have h0 : 0 ≤ Real.log (nm e.1) := le_trans (Real.log_nonneg (by norm_num)) (hL _)
  have := (elementaryTerm_frequency_bounds e h0 (hok e he)).2.2.1
  rw [← Finset.mul_sum, ← mul_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hL _).trans this) (Nat.cast_nonneg _)
end sums

theorem window {aa' n₀ h : ℕ} {j : ℤ} {ρ Z A a lX lT e₄ N : ℝ} {m es : Fin h → ℝ}
    (hh : (h : ℝ) = 40 * (aa' + 1) * (n₀ + 1)) (hj1 : lX / 40 ≤ (n₀ + 1) * j) (hj2 : (n₀ + 1) * j ≤ lX / 20)
    (hlX : lX = N * lT) (hN : 4 * e₄ + 1 ≤ N) (he₄ : 0 ≤ e₄) (hlT : 4 * (h : ℝ) ^ 2 + 4 ≤ lT)
    (hm : ∀ k, -(h : ℝ) ≤ m k ∧ m k ≤ h) (hes : ∀ k, 0 ≤ es k ∧ es k ≤ h)
    (hZ : Z = ∑ k, (m k + j + es k)) (hA : A = a + e₄ * lT) (ha : a < 1)
    (h1 : 0 ≤ ρ + Z) (h2 : ρ + Z ≤ 2 * A) :
    -(2 * aa' + 5 / 2) * lX ≤ ρ ∧ ρ ≤ -(aa' + 1 / 2) * lX := by
  have hZ1 : Z ≤ h * (j + h + h) := by
    rw [hZ]
    have : ∑ k, (m k + j + es k) ≤ ∑ _k : Fin h, ((h : ℝ) + j + h) :=
      Finset.sum_le_sum fun k _ => by linarith [(hm k).2, (hes k).2]
    simp at this; linarith
  have hZ2 : h * (j - h) ≤ Z := by
    rw [hZ]
    have : ∑ _k : Fin h, ((j : ℝ) - h) ≤ ∑ k, (m k + j + es k) :=
      Finset.sum_le_sum fun k _ => by linarith [(hm k).1, (hes k).1]
    simp at this; linarith
  have hhj : (h : ℝ) * j = 40 * (aa' + 1) * ((n₀ + 1) * j) := by rw [hh]; ring
  have haa : (0 : ℝ) ≤ aa' := Nat.cast_nonneg _
  have hlT0 : 0 ≤ lT := le_trans (by positivity) hlT
  have hN1 : 1 ≤ N := by linarith
  have hlX1 : lT ≤ lX := by rw [hlX]; nlinarith
  constructor
  · nlinarith
  · nlinarith

end ArtinGaloisProofs.WeightFactorizationAssembly
