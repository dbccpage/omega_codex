import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.WeightRowsDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vecMul_derivative_of_weight_row_atEveryPrime (hp3 : 2 ≤ p) {R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p]} {Th : Fin R → Fin R → ℂ_[p]}
    (hDer : isSenDerivMatrix p H V Th) (e x : Fin R → ℂ_[p]) (k : ℤ)
    {H' : Subgroup (padicInertiaSubgroup p)} (hH' : IsOpen (H' : Set (padicInertiaSubgroup p))) (c : padicInertiaSubgroup p → ℂ_[p])
    (he : ∀ σ ∈ H, Matrix.vecMul e (Matrix.of (V σ)) = e ∧ ∀ j, σ • e j = e j)
    (hx : ∀ σ ∈ H', Matrix.vecMul x (Matrix.of (V σ)) =
      cyclotomicCharPow p σ k • (fun j => σ • x j) + c σ • e) :
    Matrix.vecMul e (Matrix.of Th) = 0 ∧
      ∃ b : ℂ_[p], Matrix.vecMul x (Matrix.of Th) = (k : ℂ_[p]) • x + b • e := by
  have hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
    AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen_atEveryPrime hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)
  have hH2 : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hH.inter hH'
  have hw : ∀ v w, hasSenDerivAt p H V v w → w = Matrix.of Th *ᵥ v := fun v w h => by
    rw [hDer.1 v w (c0_fin _) h, infiniteMatrixMulVec_eq_mulVec]
  have hew : ∀ v w, hasSenDerivAt p H V v w → e ⬝ᵥ w = 0 := fun v w h =>
    row_fixed p hD0 e he h
  have hL : ∀ c' : padicInertiaSubgroup p → ℂ_[p], (∀ σ ∈ H', Matrix.vecMul x (Matrix.of (V σ)) =
      cyclotomicCharPow p σ k • (fun j => σ • x j) + c' σ • e) →
      ∀ σ ∈ H ⊓ H', ∀ v, twoRowMatrix p x e *ᵥ semilinearMatrixAction p V σ v =
        semilinearMatrixAction p (weightTriangularAction p k c') σ (twoRowMatrix p x e *ᵥ v) := fun c' hx' σ hσ v =>
    twoRowMatrix_rho p x e k c' σ (he σ hσ.1).1 (he σ hσ.1).2 (hx' σ hσ.2) v
  have hfin : ∀ (c' : padicInertiaSubgroup p → ℂ_[p]) (b : ℂ_[p]),
      (∀ σ ∈ H', Matrix.vecMul x (Matrix.of (V σ)) =
        cyclotomicCharPow p σ k • (fun j => σ • x j) + c' σ • e) →
      (∀ u w, hasSenDerivAt p (H ⊓ H') (weightTriangularAction p k c') u w →
        w = infiniteMatrixMulVec p (weightTriangularDerivative p k b) u) →
      Matrix.vecMul x (Matrix.of Th) = (k : ℂ_[p]) • x + b • e := by
    intro c' b hx' hB
    rw [← sub_eq_zero]
    refine eq_zero_of_dotProduct_hasSenDerivAt_eq_zero p hDer _ fun u w h => ?_
    have h3 := hB _ _ (hasSenDerivAt_mulVec_of_equivariant p hH' (twoRowMatrix p x e) (hL c' hx') h)
    rw [weightTriangularDerivative_app, twoRowMatrix_mulVec, twoRowMatrix_mulVec] at h3
    have h4 := congrFun h3 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    rw [sub_dotProduct, add_dotProduct, ← dotProduct_mulVec, ← hw u w h, h4, smul_dotProduct,
      smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨eq_zero_of_dotProduct_hasSenDerivAt_eq_zero p hDer _ fun u w h => ?_, ?_⟩
  · rw [← dotProduct_mulVec, ← hw u w h, hew u w h]
  by_cases hex : ∃ v0 w0, hasSenDerivAt p H V v0 w0 ∧ e ⬝ᵥ v0 ≠ 0
  · obtain ⟨v0, w0, hD, hne⟩ := hex
    set b : ℂ_[p] := (x ⬝ᵥ w0 - k * (x ⬝ᵥ v0)) / (e ⬝ᵥ v0) with hb
    refine ⟨b, hfin c b hx fun u w hu => ?_⟩
    have hLv0 := hasSenDerivAt_mulVec_of_equivariant p hH' (twoRowMatrix p x e) (hL c hx) hD
    have hu1 : twoRowMatrix p x e *ᵥ w0 =
        infiniteMatrixMulVec p (weightTriangularDerivative p k b) (twoRowMatrix p x e *ᵥ v0) := by
      rw [weightTriangularDerivative_app, twoRowMatrix_mulVec, twoRowMatrix_mulVec]
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hb]
        field_simp
        ring
      · simp [hew v0 w0 hD]
    rw [hu1] at hLv0
    refine finite_rank_sen_holds_atEveryPrime p hp3 2 (H ⊓ H') (weightTriangularAction p k c) (weightTriangularDerivative p k b)
      ![![1, 0], twoRowMatrix p x e *ᵥ v0] hH2 ?_ ?_ u w hu
    · rw [twoRowMatrix_mulVec]
      exact lin_pair p hne
    · intro l
      fin_cases l
      · exact diff_e1 p hH2 k c b
      · exact hLv0
  · push Not at hex
    have he0 : e = 0 := eq_zero_of_dotProduct_hasSenDerivAt_eq_zero p hDer e fun u w h => hex u w h
    have hx0 : ∀ σ ∈ H', Matrix.vecMul x (Matrix.of (V σ)) =
        cyclotomicCharPow p σ k • (fun j => σ • x j) + (0 : padicInertiaSubgroup p → ℂ_[p]) σ • e := by
      intro σ hσ
      rw [hx σ hσ, he0]
      simp
    refine ⟨0, hfin 0 0 hx0 fun u w hu => ?_⟩
    refine finite_rank_sen_holds_atEveryPrime p hp3 2 (H ⊓ H') (weightTriangularAction p k 0) (weightTriangularDerivative p k 0)
      ![![1, 0], ![0, 1]] hH2 (lin_pair p one_ne_zero) ?_ u w hu
    intro l
    fin_cases l
    · exact diff_e1 p hH2 k 0 0
    · exact diff_e2 p hH2 k

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
