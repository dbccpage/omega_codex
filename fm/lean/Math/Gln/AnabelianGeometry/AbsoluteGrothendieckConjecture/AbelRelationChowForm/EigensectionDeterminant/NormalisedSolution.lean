import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.CoefficientRingMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.DifferentialEquation

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section

section Alg
variable {K : Type} [Field K] [CharZero K]

theorem sol_smul {aa y : PowerSeries K} {R : ℕ} {c : K} (hs : solvesRegularSingularOde aa R c y) (a : K) :
    solvesRegularSingularOde aa R c (C a * y) := by
  unfold solvesRegularSingularOde at hs ⊢
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
  linear_combination (C a) * hs

theorem solvesRegularSingularOde_sub {aa y y' : PowerSeries K} {R : ℕ} {c : K} (hs : solvesRegularSingularOde aa R c y)
    (hs' : solvesRegularSingularOde aa R c y') : solvesRegularSingularOde aa R c (y - y') := by
  unfold solvesRegularSingularOde at hs hs' ⊢
  rw [map_sub]
  linear_combination hs - hs'

theorem coeff_mul_of_coeff_lt_eq_zero {g F : PowerSeries K} {k : ℕ} (hF : ∀ j < k, coeff j F = 0) :
    (∀ n < k, coeff n (g * F) = 0) ∧ coeff k (g * F) = constantCoeff g * coeff k F := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain hq' : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    rw [hF q.2 (by omega), mul_zero]
  · rw [coeff_mul, Finset.sum_eq_single (0, k)]
    · rw [coeff_zero_eq_constantCoeff_apply]
    · rintro ⟨a, b⟩ hq hne
      obtain hq' : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h2 : b < k := by
        by_contra hb
        apply hne
        simp only [Prod.mk.injEq]
        constructor <;> omega
      rw [hF b h2, mul_zero]
    · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add k)) hn

theorem exists_normalized_regularSingular_solution {aa F0 : PowerSeries K} {R : ℕ} {c : K} (hs : solvesRegularSingularOde aa R c F0) (hF : F0 ≠ 0) :
    ∃ (k : ℕ) (a : K), a ≠ 0 ∧ (k : K) + constantCoeff aa = R ∧ solvesRegularSingularOde aa R c (C a * F0) ∧
      coeff k (C a * F0) = 1 ∧ ∀ n < k, coeff n (C a * F0) = 0 := by
  obtain ⟨k, hk, h1, h2⟩ := (ode_solution_order K aa F0 R c hs).1 hF
  refine ⟨k, (coeff k F0)⁻¹, inv_ne_zero h1, hk, sol_smul hs _, ?_, fun n hn => ?_⟩
  · rw [coeff_C_mul, inv_mul_cancel₀ h1]
  · rw [coeff_C_mul, h2 n hn, mul_zero]

theorem solvesRegularSingularOde_unique_of_coeff_eq {aa F G : PowerSeries K} {R : ℕ} {c : K} {k : ℕ} (hk : (k : K) + constantCoeff aa = R)
    (hF : solvesRegularSingularOde aa R c F) (hG : solvesRegularSingularOde aa R c G) (h1 : coeff k F = coeff k G) : F = G := by
  have := (ode_solution_order K aa (F - G) R c (solvesRegularSingularOde_sub hF hG)).2 k hk (by rw [map_sub, h1, sub_self])
  exact sub_eq_zero.1 this

end Alg

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem map_solution_eq_es_mul (φ : CC →+* CC) {aa F : PowerSeries CC} {R k : ℕ} {c b : CC}
    (hk : (k : CC) + constantCoeff aa = R) (hs : solvesRegularSingularOde aa R c F) (h1 : coeff k F = 1)
    (hlow : ∀ n < k, coeff n F = 0) (haa : PowerSeries.map φ aa = aa) (hc : φ c = c + b) :
    PowerSeries.map φ F = es b * F := by
  have hA := solvesRegularSingularOde_map φ hs haa
  rw [hc] at hA
  refine solvesRegularSingularOde_unique_of_coeff_eq hk hA (solvesRegularSingularOde_es_mul hs b) ?_
  rw [coeff_map, h1, map_one, (coeff_mul_of_coeff_lt_eq_zero hlow).2, h1, mul_one]
  simp [es, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]

end
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
