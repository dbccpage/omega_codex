import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Bands.GeometricSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandIntegrals
open GeneralLinearForms.EigenvectorFromZeros

theorem main : PartialFractionExpansions → GodementJacquet.St_per → LaplaceTransformBands := by
  intro hpf hper X _ μ l F w m γ hm hl hw hi hγ hF hz a b
  obtain ⟨c, p1, p2, p3⟩ := hpf m γ hm hi hγ
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  set I : ℤ → ℂ := fun n => ∫ x in {x | l x ∈ Set.Icc (a + n * w) (b + n * w)}, F x ∂μ with hI
  obtain ⟨T, h1, h2⟩ := alg q c γ I (fun j => band_periodic_sum μ l F w (γ j) hper hl hw (hγ j) hF (hz j) a b) p3
  have e1 : ∀ n : ℕ, I n = ∫ x in {x | l x ∈ Set.Icc (a + n * w) (b + n * w)}, F x ∂μ := fun n => by
    simp only [hI, Int.cast_natCast]
  have e2 : ∀ n : ℕ, I (-((n : ℤ) + (q + 1 : ℕ))) =
      ∫ x in {x | l x ∈ Set.Icc (a - (n + (q + 1 : ℕ)) * w) (b - (n + (q + 1 : ℕ)) * w)}, F x ∂μ := fun n => by
    have : ∀ t : ℝ, t + ((-((n : ℤ) + (q + 1 : ℕ)) : ℤ) : ℝ) * w = t - (n + (q + 1 : ℕ)) * w := fun t => by
      push_cast; ring
    simp only [hI, this]
  simp only [← p1, ← p2, e1, e2, mul_assoc] at h1 h2
  have K0 : (-1 : ℂ) ^ (q + 1) / (∏ j, γ j) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.2 fun j _ => hγ j)
  have s2 := (summable_mul_left_iff K0).1 h2.summable
  refine ⟨h1.summable, s2, ?_⟩
  rw [h1.tsum_eq, ← tsum_mul_left, h2.tsum_eq]

end GeneralLinearForms.Proofs₂.BandIntegrals
