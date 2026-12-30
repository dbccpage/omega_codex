import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.CoordinateChange

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ}

theorem isRed_coordinateChange_update [CharZero K] {p : ℕ} [Fact p.Prime] (r : Red p K) (hQ : AdditivePolynomialReduction p) {β : K}
    (hβp : ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1)) (hβ : ‖β‖ < 1) {j : Fin g} {κ : r.k}
    {φ : MvPolynomial (Fin g) r.k} (hφ : φ ∈ MvPolynomial.supported r.k {l : Fin g | l < j})
    {B₀ : MvPowerSeries (Fin g) K} (hB0 : constantCoeff B₀ = 0)
    (hBr : IsRed r B₀ (MvPolynomial.C κ⁻¹ * (MvPolynomial.X j - φ))) (i : Fin g) :
    constantCoeff (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j
      (subst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j (ScaledPthPowerSeries p β (X j))) B₀) i) = 0 ∧
    IsRed r (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j
      (subst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j (ScaledPthPowerSeries p β (X j))) B₀) i)
      (Function.update MvPolynomial.X j (MvPolynomial.C κ⁻¹ * (MvPolynomial.X j ^ p +
        MvPolynomial.C (r.res ((p : K) / β ^ (p - 1))) * MvPolynomial.X j - φ)) i) := by
  obtain ⟨hQr, hQg⟩ := hQ K (Fin g) β (X j) hβp hβ (isInUnitTateAlgebra_X j) (gaussNorm_X j).le
  have hRx : IsRed r (X j ^ p + C ((p : K) / β ^ (p - 1)) * X j) (MvPolynomial.X j ^ p +
      MvPolynomial.C (r.res ((p : K) / β ^ (p - 1))) * MvPolynomial.X j) :=
    ((isRed_X j).pow p).add ((isRed_C (st_normυ hβp)).mul (isRed_X j))
  have hQred := hRx.of_gaussNorm_sub_lt_one hQr hQg
  have hV0 : ∀ s, constantCoeff
      (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j (ScaledPthPowerSeries p β (X j)) s) = 0 := by
    intro s
    by_cases h : s = j
    · subst h; simpa using constantCoeff_scaledPthPowerSeries β _ (constantCoeff_X s)
    · simp [Function.update_of_ne h]
  have hVr : ∀ s, IsRed r (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j
      (ScaledPthPowerSeries p β (X j)) s) (Function.update MvPolynomial.X j (MvPolynomial.X j ^ p +
        MvPolynomial.C (r.res ((p : K) / β ^ (p - 1))) * MvPolynomial.X j) s) := by
    intro s
    by_cases h : s = j
    · subst h; simpa using hQred
    · simpa [Function.update_of_ne h] using isRed_X (r := r) (K := K) s
  have h1 := IsRed.subst hV0 hVr hBr
  have hfix : MvPolynomial.bind₁ (Function.update MvPolynomial.X j (MvPolynomial.X j ^ p +
      MvPolynomial.C (r.res ((p : K) / β ^ (p - 1))) * MvPolynomial.X j)) φ = φ :=
    st_bind_fix _ hφ (fun l hl => Function.update_of_ne (ne_of_lt hl) _ _)
  rw [map_mul, map_sub, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
    Function.update_self, hfix] at h1
  by_cases h : i = j
  · subst h
    rw [Function.update_self, Function.update_self]
    refine ⟨?_, h1⟩
    rw [constantCoeff_subst_of_zero hV0, hB0]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact ⟨constantCoeff_X i, isRed_X i⟩

end

end AbsoluteGrothendieck.UltrametricPolydiscs
