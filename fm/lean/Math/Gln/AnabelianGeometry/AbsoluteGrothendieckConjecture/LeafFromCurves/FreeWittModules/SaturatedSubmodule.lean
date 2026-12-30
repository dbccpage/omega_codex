import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.InductionStart

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {h : ℕ}

theorem coeVec_mulVec_smul (M : Matrix (Fin h) (Fin h) (ultrametricClosedUnitBallSubring K)) (c : ultrametricClosedUnitBallSubring K) (w : Fin h → ultrametricClosedUnitBallSubring K) :
    unitBallVectorCoe (M.mulVec (c • w)) = (c : K) • unitBallVectorCoe (M.mulVec w) := by
  funext i
  simp [unitBallVectorCoe, Matrix.mulVec_smul]

def unitBallMatrixPreimage (LL : Submodule K (Fin h → K)) (M : Matrix (Fin h) (Fin h) (ultrametricClosedUnitBallSubring K)) :
    Submodule (ultrametricClosedUnitBallSubring K) (Fin h → ultrametricClosedUnitBallSubring K) where
  carrier := {w | unitBallVectorCoe (M.mulVec w) ∈ LL}
  add_mem' {a b} ha hb := by
    have e : unitBallVectorCoe (M.mulVec (a + b)) = unitBallVectorCoe (M.mulVec a) + unitBallVectorCoe (M.mulVec b) := by
      funext i
      simp [unitBallVectorCoe, Matrix.mulVec_add]
    show unitBallVectorCoe (M.mulVec (a + b)) ∈ LL
    rw [e]
    exact LL.add_mem ha hb
  zero_mem' := by
    show unitBallVectorCoe (M.mulVec 0) ∈ LL
    have e : unitBallVectorCoe (M.mulVec 0) = 0 := by
      funext i
      simp [unitBallVectorCoe]
    rw [e]
    exact LL.zero_mem
  smul_mem' c w hw := by
    show unitBallVectorCoe (M.mulVec (c • w)) ∈ LL
    rw [coeVec_mulVec_smul]
    exact LL.smul_mem _ hw

theorem mem_preimageSubmodule_iff (LL : Submodule K (Fin h → K)) (M : Matrix (Fin h) (Fin h) (ultrametricClosedUnitBallSubring K))
    (w : Fin h → ultrametricClosedUnitBallSubring K) : w ∈ unitBallMatrixPreimage LL M ↔ unitBallVectorCoe (M.mulVec w) ∈ LL := Iff.rfl

theorem mem_preimageSubmodule_of_smul_mem (LL : Submodule K (Fin h → K)) (M : Matrix (Fin h) (Fin h) (ultrametricClosedUnitBallSubring K))
    (c : ultrametricClosedUnitBallSubring K) (w : Fin h → ultrametricClosedUnitBallSubring K) (hc : c ≠ 0) (hw : c • w ∈ unitBallMatrixPreimage LL M) :
    w ∈ unitBallMatrixPreimage LL M := by
  rw [mem_preimageSubmodule_iff] at hw ⊢
  rw [coeVec_mulVec_smul] at hw
  have hc' : (c : K) ≠ 0 := fun h0 => hc (Subtype.ext h0)
  exact (LL.smul_mem_iff hc').1 hw

theorem norm_eq_one_of_isUnit_unitBall {u : ultrametricClosedUnitBallSubring K} (hu : IsUnit u) : ‖(u : K)‖ = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have e : (u : K) * (v : K) = 1 := by
    have := congrArg (fun t : ultrametricClosedUnitBallSubring K => (t : K)) hv
    simpa using this
  have h1 : ‖(u : K)‖ * ‖(v : K)‖ = 1 := by rw [← norm_mul, e, norm_one]
  have hu1 : ‖(u : K)‖ ≤ 1 := u.2
  have hv1 : ‖(v : K)‖ ≤ 1 := v.2
  exact le_antisymm hu1 (by nlinarith [norm_nonneg (u : K), norm_nonneg (v : K)])

end

end AbsoluteGrothendieck.TiltCurvesLeaf
