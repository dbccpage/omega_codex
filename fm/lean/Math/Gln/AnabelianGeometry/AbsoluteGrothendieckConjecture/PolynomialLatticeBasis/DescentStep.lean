import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNormRational
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.HenselFactor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.LinearAlgebraModIrreducible

open Polynomial Matrix

namespace AbsoluteGrothendieck


section Norm

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem exists_scalar_gaussNorm_normalize {m : ℕ} (v : Fin m → F[X]) (hv : v ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ j, (∀ i, abGaussP (C c * v i) ≤ 1) ∧ abGaussP (C c * v j) = 1 := by
  classical
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
  haveI : Nonempty (Fin m) := ⟨i0⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => abGaussP (v i))
  have hpos : 0 < abGaussP (v j) := lt_of_lt_of_le
    (pos_iff_ne_zero.2 fun h => hi0 ((gaussP_eq_zero_iff _).1 h)) (hj i0)
  obtain ⟨k, hk⟩ := exists_coeff_eq_gaussP (v j)
  have ha : (v j).coeff k ≠ 0 := by
    intro h; rw [h, nnnorm_zero] at hk; exact hpos.ne hk
  have hna : 0 < ‖(v j).coeff k‖₊ := nnnorm_pos.2 ha
  refine ⟨((v j).coeff k)⁻¹, inv_ne_zero ha, j, fun i => ?_, ?_⟩
  · rw [gaussP_C_mul, nnnorm_inv, hk]
    calc (abGaussP (v j))⁻¹ * abGaussP (v i) ≤ (abGaussP (v j))⁻¹ * abGaussP (v j) :=
          mul_le_mul_of_nonneg_left (hj i) zero_le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [gaussP_C_mul, nnnorm_inv, hk, inv_mul_cancel₀ hpos.ne']

variable [CompleteSpace F]

theorem exists_reducedDegree_det_lt {m : ℕ} (g : Matrix (Fin m) (Fin m) (RatFunc F))
    (e : Matrix (Fin m) (Fin m) F[X]) (he : e.det ≠ 0)
    (h1 : ∀ i j, abGaussR ((g⁻¹ * e.map (algebraMap F[X] (RatFunc F))) i j) ≤ 1)
    (h2 : abGaussR (g⁻¹ * e.map (algebraMap F[X] (RatFunc F))).det = 1)
    (hd : 0 < gaussReducedDegree e.det) :
    ∃ e' : Matrix (Fin m) (Fin m) F[X], e'.det ≠ 0 ∧
      (∀ i j, abGaussR ((g⁻¹ * e'.map (algebraMap F[X] (RatFunc F))) i j) ≤ 1) ∧
      abGaussR (g⁻¹ * e'.map (algebraMap F[X] (RatFunc F))).det = 1 ∧
      gaussReducedDegree e'.det < gaussReducedDegree e.det := by
  classical
  set am := algebraMap F[X] (RatFunc F) with ham
  obtain ⟨ρ, hρm, hρd, hρ1, hρdvd⟩ := hensel_exists_monic_dvd_gaussNorm_le_one e.det he hd
  obtain ⟨σ, hσm, hσirr, hσdvd⟩ := irr_factor ρ hρm hρd
  have hσ1 : abGaussP σ ≤ 1 := monic_factor_le ρ σ hρm hρ1 hσm hσdvd
  obtain ⟨hσn, hσr⟩ := gaussReducedDegree_eq_natDegree_of_monic σ hσm hσ1
  have hσne : σ ≠ 0 := hσm.ne_zero
  obtain ⟨v, hv0, hvdeg, hvdvd⟩ := exists_dvd_mulVec_of_irreducible_dvd_det e σ hσm hσirr (hσdvd.trans hρdvd)
  obtain ⟨c, hc, j, hw1, hwj⟩ := exists_scalar_gaussNorm_normalize v hv0
  set w : Fin m → F[X] := fun i => C c * v i with hw
  have hwdeg : ∀ i, (w i).degree < σ.degree := fun i => by
    simp only [hw, degree_C_mul hc]; exact hvdeg i
  have hwdvd : ∀ k, σ ∣ (e *ᵥ w) k := fun k => by
    have : w = C c • v := by funext i; simp [hw]
    rw [this, Matrix.mulVec_smul]
    exact Dvd.dvd.mul_left (hvdvd k) _
  obtain ⟨hmap, hdet⟩ := updateCol_mulVec_divByMonic e σ hσm w hwdvd j
  set e' := e.updateCol j (fun k => (e *ᵥ w) k /ₘ σ) with he'
  set U : Matrix (Fin m) (Fin m) (RatFunc F) :=
    (1 : Matrix (Fin m) (Fin m) (RatFunc F)).updateCol j (fun i => am (w i) / am σ) with hU
  have hwj' : abGaussP (w j) = 1 := hwj
  have hw1' : ∀ i, abGaussP (w i) ≤ 1 := hw1
  have hwj0 : w j ≠ 0 := by
    intro h; rw [h, (gaussP_eq_zero_iff (0 : F[X])).2 rfl] at hwj'; exact zero_ne_one hwj'
  have hfrac : ∀ i, abGaussR (am (w i) / am σ) = abGaussP (w i) := fun i => by
    rw [gaussR_div _ _ hσne, hσn, div_one]
  refine ⟨e', ?_, ?_, ?_, ?_⟩
  · intro h0
    have : e.det * w j = 0 := by rw [← hdet, h0, zero_mul]
    exact (mul_ne_zero he hwj0) this
  · intro a b
    rw [hmap, ← Matrix.mul_assoc]
    refine gaussR_matMul_le _ U h1 ?_ a b
    intro i k
    rw [hU, Matrix.updateCol_apply]
    split_ifs with hk
    · rw [hfrac]; exact hw1' i
    · rw [Matrix.one_apply]
      split_ifs
      · rw [gaussR_one]
      · rw [gaussR_zero]; exact zero_le_one
  · rw [hmap, ← Matrix.mul_assoc, Matrix.det_mul, gaussR_mul, h2, one_mul, hU,
      det_updateCol_one, hfrac, hwj']
  · have hne : e'.det ≠ 0 := by
      intro h0
      have : e.det * w j = 0 := by rw [← hdet, h0, zero_mul]
      exact (mul_ne_zero he hwj0) this
    have h3 := congrArg gaussReducedDegree hdet
    rw [gaussReducedDegree_mul _ _ hne hσne, gaussReducedDegree_mul _ _ he hwj0, hσr] at h3
    have h4 : gaussReducedDegree (w j) < σ.natDegree :=
      lt_of_le_of_lt (gaussReducedDegree_le_natDegree _) (natDegree_lt_natDegree hwj0 (hwdeg j))
    omega

end Norm

end AbsoluteGrothendieck
