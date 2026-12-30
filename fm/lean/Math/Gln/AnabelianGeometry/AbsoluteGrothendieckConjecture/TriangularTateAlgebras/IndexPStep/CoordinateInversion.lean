import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.PrincipalUnitNorms

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

theorem st_B0 {p : ℕ} [Fact p.Prime] (r : Red p K) (hFr : FreenessStatement p) (hPA : TriangularSubstitutionAutomorphism)
    {f : MvPowerSeries (Fin g) K} {j : Fin g} {κ : r.k} {φ : MvPolynomial (Fin g) r.k}
    (hf0 : constantCoeff f = 0) (hfb : IsRed r f (MvPolynomial.C κ * MvPolynomial.X j + φ))
    (hκ : κ ≠ 0) (hφ : φ ∈ MvPolynomial.supported r.k {l : Fin g | l < j}) :
    ∃ B₀ : MvPowerSeries (Fin g) K, IsInUnitTateAlgebra B₀ ∧ gn B₀ ≤ 1 ∧
      subst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j f) B₀ = X j ∧
      IsRed r B₀ (MvPolynomial.C κ⁻¹ * (MvPolynomial.X j - φ)) := by
  have hA0 : ∀ i, constantCoeff
      (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j f i) = 0 := by
    intro i
    by_cases h : i = j
    · subst h; simp [hf0]
    · simp [Function.update_of_ne h]
  have hAr : ∀ i, IsRed r (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j f i)
      (Function.update MvPolynomial.X j (MvPolynomial.C κ * MvPolynomial.X j + φ) i) := by
    intro i
    by_cases h : i = j
    · subst h; simpa using hfb
    · simpa [Function.update_of_ne h] using isRed_X (r := r) (K := K) i
  have hgen : ∀ P : MvPolynomial (Fin g) r.k, ∃ h : Unit → MvPolynomial (Fin g) r.k,
      P = ∑ l : Unit, (fun _ : Unit => (1 : MvPolynomial (Fin g) r.k)) l * MvPolynomial.bind₁
        (Function.update MvPolynomial.X j (MvPolynomial.C κ * MvPolynomial.X j + φ)) (h l) := by
    intro P
    obtain ⟨h, hh⟩ := (hPA r.k g j κ φ hκ hφ).1 P
    exact ⟨fun _ => h, by simpa using hh⟩
  obtain ⟨h, hh1, hh2⟩ := hFr K r (Fin g) Unit _ _ (fun _ => 1) (fun _ => 1) hA0 hAr
    (fun _ => isRed_one) hgen (X j) (isInUnitTateAlgebra_X j)
  have hX : subst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j f) (h ()) = X j := by
    simpa using hh2.symm
  have hB1 : gn (h ()) ≤ 1 := ((hh1 ()).2).trans (gaussNorm_X j).le
  obtain ⟨Bb, hBb⟩ := exists_isRed r (hh1 ()).1 ((hasIntegralCoeffs_iff_gaussNorm_le_one (hh1 ()).1).2 hB1)
  have h3 := IsRed.subst hA0 hAr hBb
  rw [hX] at h3
  have h4 := h3.unique (isRed_X j)
  have h5 := (hPA r.k g j κ φ hκ hφ).2 Bb h4
  exact ⟨h (), (hh1 ()).1, hB1, hX, h5 ▸ hBb⟩

end

end AbsoluteGrothendieck.UltrametricPolydiscs
