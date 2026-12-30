import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.PowerSeriesCongruence

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
open PowerSeries
noncomputable section

variable {K Γ : Type} [Field K] [Group Γ] [MulSemiringAction Γ K] {m : ℕ}

def ccS (σ : Γ) (E : Matrix (Fin m) (Fin m) (PowerSeries K)) : Matrix (Fin m) (Fin m) (PowerSeries K) :=
  E.map (PowerSeries.map (MulSemiringAction.toRingHom Γ K σ))

theorem seriesMatrixAction_mul (σ : Γ) (E F : Matrix (Fin m) (Fin m) (PowerSeries K)) :
    ccS σ (E * F) = ccS σ E * ccS σ F := Matrix.map_mul

theorem seriesMatrixAction_add (σ : Γ) (E F : Matrix (Fin m) (Fin m) (PowerSeries K)) :
    ccS σ (E + F) = ccS σ E + ccS σ F := by
  ext i l : 2; simp [ccS]

theorem seriesMatrixAction_one (σ : Γ) : ccS σ (1 : Matrix (Fin m) (Fin m) (PowerSeries K)) = 1 := by
  unfold ccS; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem seriesMatrixAction_comp (σ τ : Γ) (E : Matrix (Fin m) (Fin m) (PowerSeries K)) :
    ccS (σ * τ) E = ccS σ (ccS τ E) := by
  ext i l j; simp [ccS, PowerSeries.coeff_map, mul_smul]

theorem seriesMatrixAction_map_coeff (σ : Γ) (E : Matrix (Fin m) (Fin m) (PowerSeries K)) (k : ℕ) :
    (ccS σ E).map (coeff k) = (E.map (coeff k)).map (fun a => σ • a) := by
  ext i l; simp [ccS, PowerSeries.coeff_map]

theorem cc_L {k : ℕ} (σ : Γ) (c g Rm : Matrix (Fin m) (Fin m) (PowerSeries K))
    (hc0 : c.map constantCoeff = 1) (hR : matrixModXPow k Rm 0) :
    (c * ccS σ (g + Rm)).map (coeff k) =
      (c * ccS σ g).map (coeff k) + (Rm.map (coeff k)).map (fun a => σ • a) := by
  have h1 : matrixModXPow k (ccS σ Rm) 0 := by
    intro i l
    have := map_dvd (PowerSeries.map (MulSemiringAction.toRingHom Γ K σ)) (hR i l)
    simpa [ccS] using this
  have h2 := cc_mat_low c (ccS σ Rm) h1
  rw [hc0, Matrix.one_mul, seriesMatrixAction_map_coeff] at h2
  rw [seriesMatrixAction_add, Matrix.mul_add, ← h2]
  ext i l; simp

def ccB (c : Γ → Matrix (Fin m) (Fin m) (PowerSeries K)) (g : Matrix (Fin m) (Fin m) (PowerSeries K))
    (k : ℕ) (σ : Γ) : Matrix (Fin m) (Fin m) K := (c σ * ccS σ g).map (coeff k)

theorem coefficientCocycle_mul {k : ℕ} (c : Γ → Matrix (Fin m) (Fin m) (PowerSeries K))
    (hc0 : ∀ σ, (c σ).map constantCoeff = 1) (hcm : ∀ σ τ, c (σ * τ) = c σ * ccS σ (c τ))
    (g : Matrix (Fin m) (Fin m) (PowerSeries K)) (hgk : g.map (coeff k) = 0)
    (hg : ∀ σ, matrixModXPow k (c σ * ccS σ g) g) (σ τ : Γ) :
    ccB c g k (σ * τ) = ccB c g k σ + (ccB c g k τ).map (fun a => σ • a) := by
  have e0 : g + (c τ * ccS τ g - g) = c τ * ccS τ g := by abel
  have e : c (σ * τ) * ccS (σ * τ) g = c σ * ccS σ (g + (c τ * ccS τ g - g)) := by
    rw [hcm, seriesMatrixAction_comp, e0, seriesMatrixAction_mul, Matrix.mul_assoc]
  have hR : matrixModXPow k (c τ * ccS τ g - g) 0 := by
    intro i l; simpa using hg τ i l
  unfold ccB
  rw [e, cc_L σ (c σ) g _ (hc0 σ) hR]
  congr 2
  ext i l
  have := congrFun (congrFun hgk i) l
  simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.zero_apply] at this ⊢
  rw [this, sub_zero]

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
