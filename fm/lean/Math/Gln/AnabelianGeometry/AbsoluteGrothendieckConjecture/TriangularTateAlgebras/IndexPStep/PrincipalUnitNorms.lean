import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.Substitution

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ τ : Type} {g : ℕ}

theorem gaussNorm_le_one_of_sub_one_lt {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (h : gn (f - 1) < 1) : gn f ≤ 1 := by
  have e : f = (f - 1) + 1 := by ring
  rw [e]
  refine (gaussNorm_add_le_max₂ (hf.sub isInUnitTateAlgebra_one) isInUnitTateAlgebra_one).trans ?_
  rw [gaussNorm_one]; exact max_le h.le le_rfl

theorem gaussNorm_mul_sub_one_lt {u v : MvPowerSeries σ K} (hu : IsInUnitTateAlgebra u) (hv : IsInUnitTateAlgebra v) (h1 : gn (u - 1) < 1)
    (h2 : gn (v - 1) < 1) : gn (u * v - 1) < 1 := by
  have e : u * v - 1 = (u - 1) * (v - 1) + ((u - 1) + (v - 1)) := by ring
  have ru := hu.sub isInUnitTateAlgebra_one
  have rv := hv.sub isInUnitTateAlgebra_one
  rw [e]
  refine lt_of_le_of_lt (gaussNorm_add_le_max₂ (ru.mul rv) (ru.add rv)) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (gaussNorm_mul_le₂ ru rv) ?_
    calc gn (u - 1) * gn (v - 1) ≤ gn (u - 1) * 1 :=
          mul_le_mul_of_nonneg_left h2.le (gaussNorm_nonneg₂ _)
      _ < 1 := by rw [mul_one]; exact h1
  · exact lt_of_le_of_lt (gaussNorm_add_le_max₂ ru rv) (max_lt h1 h2)

theorem st_subst_unit [Fintype σ] {a : σ → MvPowerSeries τ K} (h0 : ∀ i, constantCoeff (a i) = 0)
    (hr : ∀ i, IsInUnitTateAlgebra (a i)) (hi : ∀ i, HasIntegralCoeffs₃ (a i)) {q : MvPowerSeries σ K} (hq : IsInUnitTateAlgebra q)
    (h : gn (q - 1) < 1) : IsInUnitTateAlgebra (subst a q) ∧ gn (subst a q - 1) < 1 := by
  have hs := st_hs (K := K) h0
  have e : subst a q - 1 = subst a (q - 1) := by rw [subst_sub hs, st_subst_one hs]
  obtain ⟨r1, g1⟩ := isInUnitTateAlgebra_subst_and_gaussNorm_le h0 hr hi (hq.sub isInUnitTateAlgebra_one)
  refine ⟨?_, ?_⟩
  · have : subst a q = subst a (q - 1) + 1 := by rw [← e]; ring
    rw [this]; exact r1.add isInUnitTateAlgebra_one
  · rw [e]; exact lt_of_le_of_lt g1 h

theorem hasIntegralCoeffs_X (i : σ) : HasIntegralCoeffs₃ (X i : MvPowerSeries σ K) := (hasIntegralCoeffs_iff_gaussNorm_le_one (isInUnitTateAlgebra_X i)).2 (gaussNorm_X i).le

theorem isInUnitTateAlgebra_inL_and_gaussNorm_le {f : MvPowerSeries (Fin g) K} (hf : IsInUnitTateAlgebra f) : IsInUnitTateAlgebra (inL f) ∧ gn (inL f) ≤ gn f :=
  isInUnitTateAlgebra_subst_and_gaussNorm_le (fun _ => by simp) (fun _ => isInUnitTateAlgebra_X _) (fun _ => hasIntegralCoeffs_X _) hf

theorem isInUnitTateAlgebra_inR_and_gaussNorm_le {f : MvPowerSeries (Fin g) K} (hf : IsInUnitTateAlgebra f) : IsInUnitTateAlgebra (inR f) ∧ gn (inR f) ≤ gn f :=
  isInUnitTateAlgebra_subst_and_gaussNorm_le (fun _ => by simp) (fun _ => isInUnitTateAlgebra_X _) (fun _ => hasIntegralCoeffs_X _) hf

theorem isInUnitTateAlgebra_inL_and_gaussNorm_sub_one_lt {f : MvPowerSeries (Fin g) K} (hf : IsInUnitTateAlgebra f) (h : gn (f - 1) < 1) :
    IsInUnitTateAlgebra (inL f) ∧ gn (inL f - 1) < 1 :=
  st_subst_unit (fun _ => by simp) (fun _ => isInUnitTateAlgebra_X _) (fun _ => hasIntegralCoeffs_X _) hf h

theorem st_inR_unit {f : MvPowerSeries (Fin g) K} (hf : IsInUnitTateAlgebra f) (h : gn (f - 1) < 1) :
    IsInUnitTateAlgebra (inR f) ∧ gn (inR f - 1) < 1 :=
  st_subst_unit (fun _ => by simp) (fun _ => isInUnitTateAlgebra_X _) (fun _ => hasIntegralCoeffs_X _) hf h

variable {p : ℕ} [Fact p.Prime] {r : Red p K}

theorem isRed_inL_rename {f : MvPowerSeries (Fin g) K} {P : MvPolynomial (Fin g) r.k} (hf : IsRed r f P) :
    IsRed r (inL f) (MvPolynomial.rename Sum.inl P) := by
  have h := IsRed.subst (a := fun i : Fin g => (X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) K))
    (A := fun i : Fin g => MvPolynomial.X (Sum.inl i)) (fun _ => by simp) (fun _ => isRed_X _) hf
  rw [st_bind_X_comp] at h
  exact h

theorem st_inR_red {f : MvPowerSeries (Fin g) K} {P : MvPolynomial (Fin g) r.k} (hf : IsRed r f P) :
    IsRed r (inR f) (MvPolynomial.rename Sum.inr P) := by
  have h := IsRed.subst (a := fun i : Fin g => (X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K))
    (A := fun i : Fin g => MvPolynomial.X (Sum.inr i)) (fun _ => by simp) (fun _ => isRed_X _) hf
  rw [st_bind_X_comp] at h
  exact h

end

end AbsoluteGrothendieck.UltrametricPolydiscs
