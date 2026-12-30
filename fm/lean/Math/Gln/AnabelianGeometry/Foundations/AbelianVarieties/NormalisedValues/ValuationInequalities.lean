import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ScalingConstants

noncomputable section

open Classical

namespace PadicSections.G.ValuationBoundOfPower

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

theorem key_alg {Ω : Type} [Field Ω] (ψ a F z q CZ Cy χc χβ P : Ω) (ν e n₁ : ℕ)
    (hCy : Cy ≠ 0) (hχc : χc ≠ 0) (hχβ : χβ ≠ 0)
    (h1 : a ^ (e ^ 2) * Cy ^ (ν * e ^ 2) * χβ ^ (ν * e ^ 2) = P)
    (h2 : P ^ 2 * Cy ^ (2 * ν) = Cy ^ (2 * ν * e ^ 2))
    (h3 : ψ * χc ^ ν = a * F ^ (e ^ 2)) (h4 : F = z * q ^ ν)
    (h5 : q ^ ((e ^ 2 * n₁) ^ 2) = CZ * Cy ^ (n₁ ^ 2) * (χc * χβ) ^ (n₁ * (e ^ 2 * n₁))) :
    ψ ^ (2 * (e ^ 2 * n₁) ^ 2) = z ^ (2 * e ^ 2 * (e ^ 2 * n₁) ^ 2) * CZ ^ (2 * ν * e ^ 2) := by
  have hψ : ψ = a * (z * q ^ ν) ^ (e ^ 2) / χc ^ ν := by
    rw [← h4, ← h3]
    field_simp
  have ha : a ^ (e ^ 2) = P / (Cy ^ (ν * e ^ 2) * χβ ^ (ν * e ^ 2)) := by
    rw [← h1]
    field_simp
  have hP : P ^ 2 = Cy ^ (2 * ν * e ^ 2) / Cy ^ (2 * ν) := by
    rw [← h2]
    field_simp
  have e1 : (a * (z * q ^ ν) ^ (e ^ 2) / χc ^ ν) ^ (2 * (e ^ 2 * n₁) ^ 2) =
      (a ^ (e ^ 2)) ^ (2 * e ^ 2 * n₁ ^ 2) * z ^ (2 * e ^ 2 * (e ^ 2 * n₁) ^ 2) *
        (q ^ ((e ^ 2 * n₁) ^ 2)) ^ (2 * ν * e ^ 2) / χc ^ (ν * (2 * (e ^ 2 * n₁) ^ 2)) := by
    ring
  rw [hψ, e1, ha, h5, div_pow, show P ^ (2 * e ^ 2 * n₁ ^ 2) = (P ^ 2) ^ (e ^ 2 * n₁ ^ 2) by ring, hP]
  field_simp
  ring_nf
  rw [inv_pow, mul_assoc (Cy ^ _), mul_assoc (Cy ^ _)]
  field_simp

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem thetaMultiplier_add {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (u v : T.M) (hu : u ∈ T.Λ) (hv : v ∈ T.Λ) :
    T.cx (u + v) = T.cx u * T.cx v * T.χx u v := by
  have h2 := (hT.o2 ⟨u, hu⟩ ⟨v, hv⟩).2
  have e : (⟨u + v, T.Λ.add_mem hu hv⟩ : T.Λ) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
  simp only [ThetaVarietyData.cx, ThetaVarietyData.χx, ThetaVarietyData.χv, hu, hv, T.Λ.add_mem hu hv, dite_true, e, h2, Units.val_mul]

theorem chi_symm {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (u v : T.M) (hu : u ∈ T.Λ) (hv : v ∈ T.Λ) :
    T.χx u v = T.χx v u := by
  have h1 := (hT.o2 ⟨u, hu⟩ ⟨v, hv⟩).1
  simp only [ThetaVarietyData.χx, ThetaVarietyData.χv, hu, hv, dite_true]
  exact congrArg (fun x : Additive Ωˣ => ((Additive.toMul x : Ωˣ) : Ω)) h1

theorem chi_self {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hQ : ∀ (a : ℕ) (y : T.M), y ∈ T.Λ → T.cx (a • y) = T.cx y ^ (a ^ 2)) (y : T.M) (hy : y ∈ T.Λ) :
    T.χx y y = T.cx y ^ 2 := by
  have h1 := thetaMultiplier_add T hT y y hy hy
  have h2 := hQ 2 y hy
  rw [two_nsmul] at h2
  rw [h2] at h1
  have hc := PadicSections.G.IteratedTranslation.thetaMultiplier_ne_zero₃ T y
  have h3 : T.cx y ^ 2 * (T.χx y y - T.cx y ^ 2) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (pow_ne_zero _ hc)
  · exact sub_eq_zero.1 h4

theorem nz_bound {p : ℕ} (T : ThetaVarietyData K Ω) (S₀ : Finset Ω)
    (hS₀ : ∀ (w : ValuationSubring Ω) (X : T.M) (q : Ω), IsNormalisingRoot p T X q →
      ∃ γ ∈ S₀, w.valuation (T.ϑ X / q) ≤ w.valuation γ)
    (z : Ω) (hz : IsSumOfNormalisedThetaValues p T z) (w : ValuationSubring Ω) :
    ∃ γ ∈ insert 0 S₀, w.valuation z ≤ w.valuation γ := by
  obtain ⟨r, Y, q, hq, rfl⟩ := hz
  by_cases hS : S₀.Nonempty
  · obtain ⟨γm, hγm, hmax⟩ := S₀.exists_max_image (fun γ => w.valuation γ) hS
    refine ⟨γm, Finset.mem_insert_of_mem hγm, ?_⟩
    apply Valuation.map_sum_le
    intro i _
    obtain ⟨γ, hγ, hle⟩ := hS₀ w (Y i) (q i) (hq i)
    exact hle.trans (hmax γ hγ)
  · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
    apply Valuation.map_sum_le
    intro i _
    obtain ⟨γ, hγ, -⟩ := hS₀ w (Y i) (q i) (hq i)
    exact absurd ⟨γ, hγ⟩ hS

theorem val_le_of_pow (w : ValuationSubring Ω) (a b : Ω) (n : ℕ) (hn : n ≠ 0)
    (h : w.valuation a ^ n ≤ w.valuation b ^ n) : w.valuation a ≤ w.valuation b :=
  (pow_le_pow_iff_left₀ zero_le zero_le hn).1 h

end PadicSections.G.ValuationBoundOfPower
