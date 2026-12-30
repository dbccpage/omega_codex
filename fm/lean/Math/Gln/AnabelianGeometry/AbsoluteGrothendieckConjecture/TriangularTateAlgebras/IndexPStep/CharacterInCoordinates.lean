import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.CoordinateChangeReduction

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ}

theorem st_Abs {k : Type} [Field k] (p : ℕ) {j : Fin g} (κ υ : k) {φ : MvPolynomial (Fin g) k}
    (hφ : φ ∈ MvPolynomial.supported k {l : Fin g | l < j}) (l : Fin g) :
    Function.update MvPolynomial.X j (MvPolynomial.C κ⁻¹ * (MvPolynomial.X j ^ p +
      MvPolynomial.C υ * MvPolynomial.X j - φ)) l ∈ MvPolynomial.supported k {m : Fin g | m ≤ l} := by
  by_cases h : l = j
  · subst h
    rw [Function.update_self]
    have hX : (MvPolynomial.X l : MvPolynomial (Fin g) k) ∈
        MvPolynomial.supported k {m : Fin g | m ≤ l} := MvPolynomial.X_mem_supported.2 (show l ≤ l from le_rfl)
    have hφ' : φ ∈ MvPolynomial.supported k {m : Fin g | m ≤ l} :=
      MvPolynomial.supported_mono (fun m (hm : m < l) => (le_of_lt hm : m ≤ l)) hφ
    have hC : ∀ c : k, (MvPolynomial.C c : MvPolynomial (Fin g) k) ∈
        MvPolynomial.supported k {m : Fin g | m ≤ l} := fun c => Subalgebra.algebraMap_mem _ c
    exact Subalgebra.mul_mem _ (hC _) (Subalgebra.sub_mem _ (Subalgebra.add_mem _
      (Subalgebra.pow_mem _ hX _) (Subalgebra.mul_mem _ (hC _) hX)) hφ')
  · rw [Function.update_of_ne h]
    exact MvPolynomial.X_mem_supported.2 (show l ≤ l from le_rfl)

theorem st_lastFree [CompleteSpace K] {p : ℕ} [Fact p.Prime] (r : Red p K) (hFr : FreenessStatement p)
    (hPD : PolynomialSpanOverAdditiveSubring p) {A : Fin g → MvPowerSeries (Fin g) K} {j : Fin g} {κ υ : r.k}
    {φ : MvPolynomial (Fin g) r.k} (hκ : κ ≠ 0)
    (hφ : φ ∈ MvPolynomial.supported r.k {l : Fin g | l < j})
    (hA0 : ∀ i, constantCoeff (A i) = 0)
    (hAr : ∀ i, IsRed r (A i) (Function.update MvPolynomial.X j (MvPolynomial.C κ⁻¹ *
      (MvPolynomial.X j ^ p + MvPolynomial.C υ * MvPolynomial.X j - φ)) i))
    (f : MvPowerSeries (Fin g) K) (hf : IsInUnitTateAlgebra f) : ∃ h : Fin p → MvPowerSeries (Fin g) K,
      (∀ l : Fin p, IsInUnitTateAlgebra (h l) ∧ gn (h l) ≤ gn f) ∧ f = ∑ l : Fin p, X j ^ (l : ℕ) * subst A (h l) :=
  hFr K r (Fin g) (Fin p) A _ (fun l => X j ^ (l : ℕ)) (fun l => MvPolynomial.X j ^ (l : ℕ)) hA0 hAr
    (fun l => (isRed_X j).pow l) (hPD r.k g j κ υ φ hκ hφ) f hf

theorem st_e {Z Z' A : Fin g → MvPowerSeries (Fin g) K} (hZ : Coord Z)
    (hZ'0 : ∀ i, constantCoeff (Z' i) = 0) (hA0 : ∀ i, constantCoeff (A i) = 0)
    (hAr : ∀ i, IsInUnitTateAlgebra (A i)) (hAi : ∀ i, HasIntegralCoeffs₃ (A i)) (hcomp : ∀ i, Z i = subst Z' (A i))
    {E q q' : MvPowerSeries (Fin g) K} {β : K} {j : Fin g} (hβ0 : β ≠ 0) (hβ : ‖β‖ < 1)
    (hq : IsInUnitTateAlgebra q) (hq1 : gn (q - 1) < 1) (hqq : q * q' = 1)
    (hZ'j : Z' j = C β⁻¹ * (E * subst Z q' - 1)) :
    IsInUnitTateAlgebra (subst A q * (1 + C β * X j)) ∧ gn (subst A q * (1 + C β * X j)) ≤ 1 ∧
      E = subst Z' (subst A q * (1 + C β * X j)) := by
  have hs := hZ.hasSubst
  have hs' : HasSubst Z' := st_hs hZ'0
  have hsA : HasSubst A := st_hs hA0
  obtain ⟨r1, g1⟩ := isInUnitTateAlgebra_subst_and_gaussNorm_le hA0 hAr hAi hq
  have r2 : IsInUnitTateAlgebra (1 + C β * X j : MvPowerSeries (Fin g) K) := isInUnitTateAlgebra_one.add ((isInUnitTateAlgebra_C β).mul (isInUnitTateAlgebra_X j))
  refine ⟨r1.mul r2, ?_, ?_⟩
  · refine (gaussNorm_mul_le₂ r1 r2).trans ?_
    have h1 : gn (subst A q) ≤ 1 := g1.trans (gaussNorm_le_one_of_sub_one_lt hq hq1)
    have h2 : gn (1 + C β * X j : MvPowerSeries (Fin g) K) ≤ 1 := by
      refine (gaussNorm_add_le_max₂ isInUnitTateAlgebra_one ((isInUnitTateAlgebra_C β).mul (isInUnitTateAlgebra_X j))).trans (max_le gaussNorm_one.le ?_)
      rw [gaussNorm_C_mul, gaussNorm_X, mul_one]; exact hβ.le
    calc gn (subst A q) * gn (1 + C β * X j) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (gaussNorm_nonneg₂ _) zero_le_one
      _ = 1 := one_mul 1
  · have hZZ : (fun i => subst Z' (A i)) = Z := funext fun i => (hcomp i).symm
    have eG : 1 + C β * Z' j = E * subst Z q' := by
      rw [hZ'j, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ0, map_one, one_mul]; ring
    rw [subst_mul hs', subst_add hs', st_subst_one hs', subst_C_mul hs', subst_X hs', eG,
      subst_comp_subst_apply hsA hs', hZZ]
    calc E = E * subst Z (q * q') := by rw [hqq, st_subst_one hs, mul_one]
      _ = subst Z q * (E * subst Z q') := by rw [subst_mul hs]; ring

end

end AbsoluteGrothendieck.UltrametricPolydiscs
