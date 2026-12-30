import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.BoundedCocycleFrame
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.SubgroupCoboundary

namespace AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries
noncomputable section

section Pure
variable {K Γ : Type} [NontriviallyNormedField K] [CharZero K] [Group Γ] [MulSemiringAction Γ K] {m : ℕ}

theorem constantCoeff_expSeries₂ (a : K) : constantCoeff (es a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [es, coeff_rescale]

theorem coeff_one_expSeries (a : K) : coeff 1 (es a) = a := by simp [es, coeff_rescale]

theorem map_constantCoeff_es_smul (a : K) (E : Matrix (Fin m) (Fin m) (PowerSeries K)) :
    (es a • E).map constantCoeff = E.map constantCoeff := by
  ext i l; simp [constantCoeff_expSeries₂]

omit [CharZero K] in
theorem matrixModXPow_one_iff {E F : Matrix (Fin m) (Fin m) (PowerSeries K)} :
    matrixModXPow 1 E F ↔ E.map constantCoeff = F.map constantCoeff := by
  rw [matrixModXPow_iff, ← Matrix.ext_iff]; simp

theorem coeff_one_diag_cocycle_and_coboundary (c : Γ → Matrix (Fin m) (Fin m) (PowerSeries K)) (hc0 : ∀ σ, (c σ).map constantCoeff = 1)
    (hcm : ∀ σ τ, c (σ * τ) = c σ * ccS σ (c τ)) (la : Γ → K) (i0 : Fin m) (H : Subgroup Γ)
    (gh : Matrix (Fin m) (Fin m) (PowerSeries K)) (hdet : (gh.map constantCoeff).det ≠ 0)
    (hH : ∀ σ ∈ H, matrixModXPow 2 ((es (la σ) • c σ) * ccS σ gh) gh) :
    (∀ σ τ, coeff 1 (c (σ * τ) i0 i0) = coeff 1 (c σ i0 i0) + σ • coeff 1 (c τ i0 i0)) ∧
      ∃ w : K, ∀ σ ∈ H, la σ + coeff 1 (c σ i0 i0) = σ • w - w := by
  have h1 : (1 : Matrix (Fin m) (Fin m) (PowerSeries K)).map (coeff 1) = 0 := by
    ext i l; by_cases h : i = l <;> simp [Matrix.one_apply, h, coeff_one]
  have h2 : (1 : Matrix (Fin m) (Fin m) (PowerSeries K)).map constantCoeff = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨fun σ τ => ?_, ?_⟩
  · have := coefficientCocycle_mul c hc0 hcm 1 h1 (fun σ => by rw [seriesMatrixAction_one, Matrix.mul_one, matrixModXPow_one_iff, hc0, h2]) σ τ
    simpa [ccB, seriesMatrixAction_one] using congrFun (congrFun this i0) i0
  · obtain ⟨D1, hD1⟩ := nextCoeffCocycle_coboundary_on_subgroup (fun σ => es (la σ) • c σ) (fun σ => by rw [map_constantCoeff_es_smul, hc0]) 1 h1
      (fun σ => by rw [seriesMatrixAction_one, Matrix.mul_one, matrixModXPow_one_iff, map_constantCoeff_es_smul, hc0, h2]) H gh hdet hH
    refine ⟨-D1 i0 i0, fun σ hσ => ?_⟩
    have h3 := congrFun (congrFun (hD1 σ hσ) i0) i0
    have h4 : constantCoeff (c σ i0 i0) = 1 := by simpa using congrFun (congrFun (hc0 σ) i0) i0
    simp only [ccB, seriesMatrixAction_one, Matrix.mul_one, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coeff_one_mul,
      constantCoeff_expSeries₂, coeff_one_expSeries, h4, mul_one, Matrix.sub_apply] at h3
    rw [smul_neg]; linear_combination h3

theorem matrixModXPow_expSeries_smul {k : ℕ} (σ : Γ) (c gh : Matrix (Fin m) (Fin m) (PowerSeries K)) (a : K)
    (hH : matrixModXPow k ((es (σ • a - a) • c) * ccS σ gh) gh) : matrixModXPow k (c * ccS σ (es a • gh)) (es a • gh) := by
  have e1 : ccS σ (es a • gh) = (es a * es (σ • a - a)) • ccS σ gh := by
    rw [← expSeries_add₅, add_sub_cancel]
    ext1 i l
    simp only [ccS, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, seriesCombinations_map_es]; rfl
  intro i l
  have := (hH i l).mul_left (es a)
  rw [e1, Matrix.mul_smul, mul_smul, ← Matrix.smul_mul]
  simpa only [Matrix.smul_apply, smul_eq_mul, mul_sub] using this
end Pure

variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (D : PlaneClassData p h R)

theorem exists_finiteIndex_matrixModXPow_twisted (hJ : CocycleTrivialModPow p) {e : Fin m → Fin R → IteratedPowerSeries D.K} (he : ∀ i, IsThetaEigenvector D.T D.x (e i))
    (hli : LinearIndependent D.K (fun i => fun r => restrictYZero (e i r)))
    {c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)} (hc : IsCocycleOfFrame D e c) (k : ℕ) :
    ∃ (H : Subgroup D.Γ) (g : Matrix (Fin m) (Fin m) (PowerSeries D.K)), H.FiniteIndex ∧ (k = 1 → H = ⊤) ∧
      (g.map constantCoeff).det ≠ 0 ∧ ∀ σ ∈ H, matrixModXPow k ((es (D.γ (D.κ σ)) • c σ) * ccS σ g) g := by
  obtain ⟨H, g, h1, h2, h3, h4⟩ := hJ h R D m (fun i => ex (-D.x) 0 • e i) (fun σ => es (D.γ (D.κ σ)) • c σ)
    (fun i => by
      funext r
      simpa using isThetaEigenvector_planeExp_smul (he i) (-D.x) 0 r)
    (by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro a ha
      refine hli a (funext fun r => ?_)
      have h0 : es (-D.x) ≠ 0 := fun h0 => by simpa [h0] using constantCoeff_expSeries₂ (-D.x)
      apply mul_left_cancel₀ h0
      simpa [Finset.mul_sum, restrictYZero_planeExp] using congrFun ha r)
    (fun σ i => by
      have e1 : (fun r => D.a2 σ ((ex (-D.x) 0 • e i) r)) = D.a2 σ (ex (-D.x) 0) • fun r => D.a2 σ (e i r) := by
        funext r; simp
      have e2 : D.a2 σ (ex (-D.x) 0) = ex (-D.x) 0 * C (es (D.γ (D.κ σ))) * D.br (-D.κ σ) := by
        rw [PB.a2, coeffMapRescale_planeExp, ← planeExp_zero_left, PB.br, ← ex_add, ← ex_add, (D.toPB.β_neg _).1, (D.toPB.β_neg _).2, D.κ_β]
        congr 1
        · simp only [MulSemiringAction.toRingHom_apply, smul_neg]; ring
        · simp
      have e3 := congrArg ((ex (-D.x) 0 * C (es (D.γ (D.κ σ))) : IteratedPowerSeries D.K) • ·) (congrFun (hc σ) i)
      simp only [PlaneClassData.star, ivC, Finset.smul_sum, smul_smul] at e3
      rw [e1, Matrix.mulVec_smul, smul_smul, e2]
      simp only [smul_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
      convert e3 using 2
      · ring
      · congr 1; ring) k
  refine ⟨H, g, h1, h2, h3, fun σ hσ => matrixModXPow_iff.mpr fun i l j hj => ?_⟩
  have := h4 σ hσ i l j hj
  rwa [Matrix.sub_apply, map_sub, sub_eq_zero] at this

end
end AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
