import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.FormalTrivialisation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.BoundedCocycleLattice

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem exists_finiteIndex_cocycle_trivial_modXPow_atEveryPrime (hJ : twistedCocycleJetTrivialAtEveryPrime p)
    {e : Fin m → Fin R → IteratedPowerSeries D.K} (he : ∀ i, IsPlaneEigenvectorModulo D.T D.cu D.x (e i) ∧ D.d (e i) = 0)
    (hli : LinearIndependent D.K (fun i => fun q => restrictYZero (wg D.cu (e i) q)))
    {c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)} (hc : frameCocycleRelationAtEveryPrime D e c) (k : ℕ) :
    ∃ (H : Subgroup D.Γ) (g : Matrix (Fin m) (Fin m) (PowerSeries D.K)), H.FiniteIndex ∧ (k = 1 → H = ⊤) ∧
      (g.map constantCoeff).det ≠ 0 ∧ ∀ σ ∈ H, matrixModXPow k ((es (D.γ (D.κ σ) + D.lg1 σ) • c σ) * ccS σ g) g := by
  obtain ⟨H, g, h1, h2, h3, h4⟩ := hJ h R D m (fun i => ex (-D.x) 0 • e i)
    (fun σ => es (D.γ (D.κ σ) + D.lg1 σ) • c σ)
    (fun i => ⟨by simpa using eigQ_ex_smul_atEveryPrime D (he i).1 (-D.x) 0, by
      rw [ConstantClassModuloVectorDataAtEveryPrime.d, planeDifferential_smul, show dP _ _ _ (e i) = 0 from (he i).2, mul_zero]⟩)
    (by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro a ha
      refine hli a (funext fun r => ?_)
      have h0 : es (-D.x) ≠ 0 := fun h0 => by simpa [h0] using constantCoeff_expSeries₂ (-D.x)
      apply mul_left_cancel₀ h0
      simpa [Finset.mul_sum, restrictYZero_planeExp, wedge_smul_right] using congrFun ha r)
    (fun σ i => by
      have e1 : (fun r => D.a2 σ ((ex (-D.x) 0 • e i) r)) = D.a2 σ (ex (-D.x) 0) • fun r => D.a2 σ (e i r) := by
        funext r; simp
      have e2 : D.a2 σ (ex (-D.x) 0) = ex (-D.x) 0 * C (es (D.γ (D.κ σ))) * D.br (-D.κ σ) := by
        rw [PBAtEveryPrime.a2, coeffMapRescale_planeExp, ← planeExp_zero_left, PBAtEveryPrime.br, ← ex_add, ← ex_add, (D.toPBAtEveryPrime.β_neg _).1, (D.toPBAtEveryPrime.β_neg _).2, D.κ_β]
        congr 1
        · simp only [MulSemiringAction.toRingHom_apply, smul_neg]; ring
        · simp
      have e3 := congrArg ((ex (-D.x) 0 * C (es (D.γ (D.κ σ) + D.lg1 σ)) : IteratedPowerSeries D.K) • ·) (congrFun (hc σ) i)
      simp only [ConstantClassModuloVectorDataAtEveryPrime.star, ivC, Finset.smul_sum, smul_smul, wedge_smul_right] at e3
      rw [wedge_sub_eq_zero_iff, e1, Matrix.mulVec_smul, smul_smul, e2]
      simp only [smul_smul, Matrix.smul_apply, smul_eq_mul, map_mul, wedge_smul_right, wedge_sum_right]
      convert e3 using 2
      · rw [planeExp_zero_left, expSeries_add₅, map_mul]; ring
      · congr 1; ring) k
  refine ⟨H, g, h1, h2, h3, fun σ hσ => matrixModXPow_iff.mpr fun i l j hj => ?_⟩
  have := h4 σ hσ i l j hj
  rwa [Matrix.sub_apply, map_sub, sub_eq_zero] at this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
