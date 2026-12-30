import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.ConvergentSolution

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] (φ : CC →+* CC)
  {h : ℕ}

theorem map_es_eq_es_map (y : CC) : PowerSeries.map φ (es y) = es (φ y) := by
  ext n
  simp only [es, coeff_map, coeff_rescale, coeff_exp, map_mul, map_pow, RingHom.map_rat_algebraMap]

theorem powerSeries_map_derivative₂ (f : PowerSeries CC) :
    PowerSeries.map φ (derivative (R := CC) f) = derivative (R := CC) (PowerSeries.map φ f) := by
  ext n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_one, map_natCast]

theorem conv_map_of_norm_eq (hφ : ∀ a, ‖φ a‖ = ‖a‖) {r : ℝ} {g : PowerSeries CC} (hg : Conv r g) :
    Conv r (PowerSeries.map φ g) := by
  unfold Conv at hg ⊢
  simpa only [coeff_map, hφ] using hg

theorem rep_map_of_fixes_beta (hφ : ∀ a, ‖φ a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} {f : PowerSeries CC}
    {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → PowerSeries CC} (hR : Rep β r f T g)
    (hβ : ∀ a, φ (β a) = β a) : Rep β r (PowerSeries.map φ f) T (fun a => PowerSeries.map φ (g a)) := by
  obtain ⟨h1, h2⟩ := hR
  refine ⟨?_, fun a ha => conv_map_of_norm_eq φ hφ (h2 a ha)⟩
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_es_eq_es_map, hβ]

theorem isCharacterTwist_map (hφ : ∀ a, ‖φ a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC} {r : ℝ}
    {ψ : AddChar (Fin h → ℤ_[p]) CC} {f f' : PowerSeries CC} (hβ : ∀ a, φ (β a) = β a)
    (hψ : ∀ a, φ (ψ a) = ψ a) (hT : isCharacterTwist β r ψ f f') :
    isCharacterTwist β r ψ (PowerSeries.map φ f) (PowerSeries.map φ f') := by
  obtain ⟨T, g, hR, hf'⟩ := hT
  refine ⟨T, _, rep_map_of_fixes_beta φ hφ hR hβ, ?_⟩
  rw [hf', map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, map_C, map_es_eq_es_map, hβ, hψ]

theorem solvesRegularSingularOde_map {aa y : PowerSeries CC} {R : ℕ} {c : CC} (hs : solvesRegularSingularOde aa R c y)
    (haa : PowerSeries.map φ aa = aa) : solvesRegularSingularOde aa R (φ c) (PowerSeries.map φ y) := by
  have e := congrArg (PowerSeries.map φ) hs
  unfold solvesRegularSingularOde
  simp only [map_add, map_mul, map_X, map_C, powerSeries_map_derivative₂, haa, map_natCast] at e
  exact e

theorem solvesRegularSingularOde_es_mul {aa y : PowerSeries CC} {R : ℕ} {c : CC} (hs : solvesRegularSingularOde aa R c y) (b : CC) :
    solvesRegularSingularOde aa R (c + b) (es b * y) := by
  unfold solvesRegularSingularOde at hs ⊢
  rw [Derivation.leibniz, AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.derivative_es, smul_eq_mul, smul_eq_mul, map_add]
  linear_combination (es b) * hs

end
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
