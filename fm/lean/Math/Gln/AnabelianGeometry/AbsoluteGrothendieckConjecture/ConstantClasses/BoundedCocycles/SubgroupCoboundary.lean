import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.CoefficientCocycle

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
open PowerSeries
noncomputable section

variable {K Γ : Type} [Field K] [Group Γ] [MulSemiringAction Γ K] {m : ℕ}

theorem nextCoeffCocycle_coboundary_on_subgroup {k : ℕ} (c : Γ → Matrix (Fin m) (Fin m) (PowerSeries K))
    (hc0 : ∀ σ, (c σ).map constantCoeff = 1) (g : Matrix (Fin m) (Fin m) (PowerSeries K))
    (hgk : g.map (coeff k) = 0) (hg : ∀ σ, matrixModXPow k (c σ * ccS σ g) g) (H : Subgroup Γ)
    (gh : Matrix (Fin m) (Fin m) (PowerSeries K)) (hdet : (gh.map constantCoeff).det ≠ 0)
    (hH : ∀ σ ∈ H, matrixModXPow (k + 1) (c σ * ccS σ gh) gh) :
    ∃ D1 : Matrix (Fin m) (Fin m) K, ∀ σ ∈ H, ccB c g k σ = D1 - D1.map (fun a => σ • a) := by
  have hu : IsUnit gh.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hdet
  set u := gh⁻¹ with hu_def
  have hgu : gh * u = 1 := Matrix.mul_nonsing_inv gh hu
  have hug : u * gh = 1 := Matrix.nonsing_inv_mul gh hu
  set h := u * g with hh
  have hfix : ∀ σ ∈ H, matrixModXPow k (ccS σ h) h := by
    intro σ hσ
    have h1 : matrixModXPow k (c σ * ccS σ gh) gh := matrixModXPow_mono (Nat.le_succ k) (hH σ hσ)
    have h2 : matrixModXPow k (u * c σ) (ccS σ u) := by
      have h3 := matrixModXPow_mul_right (ccS σ u) (matrixModXPow_mul_left u h1)
      have e1 : u * (c σ * ccS σ gh) * ccS σ u = u * c σ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← seriesMatrixAction_mul, hgu, seriesMatrixAction_one, Matrix.mul_one]
      have e2 : u * gh * ccS σ u = ccS σ u := by rw [hug, Matrix.one_mul]
      rw [e1, e2] at h3; exact h3
    have h4 := matrixModXPow_mul_right (ccS σ g) h2
    have h5 := matrixModXPow_mul_left u (hg σ)
    rw [Matrix.mul_assoc] at h4
    rw [hh, seriesMatrixAction_mul]
    exact matrixModXPow_trans (matrixModXPow_symm h4) h5
  set ht : Matrix (Fin m) (Fin m) (PowerSeries K) :=
    Matrix.of fun i l => PowerSeries.mk fun j => if j < k then coeff j (h i l) else 0 with hht
  have htf : ∀ σ ∈ H, ccS σ ht = ht := by
    intro σ hσ
    have hf := matrixModXPow_iff.mp (hfix σ hσ)
    ext i l j
    simp only [ccS, hht, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with hj
    · have := hf i l j hj
      simp only [ccS, Matrix.map_apply, PowerSeries.coeff_map] at this
      exact this
    · simp
  have hth : matrixModXPow k ht h := by
    rw [matrixModXPow_iff]; intro i l j hj; simp [hht, hj]
  set g' := gh * ht with hg'
  have hA : ∀ σ ∈ H, matrixModXPow (k + 1) (c σ * ccS σ g') g' := by
    intro σ hσ
    rw [hg', seriesMatrixAction_mul, htf σ hσ, ← Matrix.mul_assoc]
    exact matrixModXPow_mul_right ht (hH σ hσ)
  have hB : matrixModXPow k g' g := by
    have := matrixModXPow_mul_left gh hth
    rw [hh, ← Matrix.mul_assoc, hgu, Matrix.one_mul] at this
    exact this
  refine ⟨g'.map (coeff k), fun σ hσ => ?_⟩
  have hR : matrixModXPow k (g' - g) 0 := by intro i l; simpa using hB i l
  have e := cc_L σ (c σ) g (g' - g) (hc0 σ) hR
  have e2 : g + (g' - g) = g' := by abel
  rw [e2] at e
  have e3 : (g' - g).map (coeff k) = g'.map (coeff k) := by
    ext i l
    have := congrFun (congrFun hgk i) l
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.zero_apply] at this ⊢
    rw [this, sub_zero]
  rw [e3] at e
  have e4 : (c σ * ccS σ g').map (coeff k) = g'.map (coeff k) := by
    ext i l; exact (matrixModXPow_iff.mp (hA σ hσ)) i l k (Nat.lt_succ_self k)
  rw [e4] at e
  unfold ccB
  exact eq_sub_of_add_eq e.symm

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
