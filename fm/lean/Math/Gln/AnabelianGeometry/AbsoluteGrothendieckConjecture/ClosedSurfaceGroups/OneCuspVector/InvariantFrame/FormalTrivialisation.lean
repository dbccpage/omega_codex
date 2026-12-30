import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.FormalTrivialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.InvariantFrame.BoundedCocycleLattice

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries
noncomputable section

section Pure
variable {K Γ : Type} [NontriviallyNormedField K] [CharZero K] [Group Γ] [MulSemiringAction Γ K] {m : ℕ}

end Pure

variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (D : PDc p h R)

theorem exists_finiteIndex_cocycle_trivial_mod_X_pow (hJ : FormalSolutionCocycleTrivialModPow p) {e : Fin m → Fin R → IteratedPowerSeries D.K} (he : ∀ i, IsThetaEigenvector D.T D.x (e i))
    (hli : LinearIndependent D.K (fun i => fun r => restrictYZero (e i r)))
    {c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)} (hc : isFrameCocycle D e c) (k : ℕ) :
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
      simp only [PDc.star, ivC, Finset.smul_sum, smul_smul] at e3
      rw [e1, Matrix.mulVec_smul, smul_smul, e2]
      simp only [smul_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
      convert e3 using 2
      · ring
      · congr 1; ring) k
  refine ⟨H, g, h1, h2, h3, fun σ hσ => matrixModXPow_iff.mpr fun i l j hj => ?_⟩
  have := h4 σ hσ i l j hj
  rwa [Matrix.sub_apply, map_sub, sub_eq_zero] at this

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
