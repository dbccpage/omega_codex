import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.JetEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointRadius

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant

open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem multiIndex_eq_zero_of_totalDegree_le_zero {g : ℕ} {I : Fin g →₀ ℕ} (h : multiIndexTotalDegree I ≤ 0) : I = 0 := by
  rw [multiIndexTotalDegree_eq_sum, Nat.le_zero, Finset.sum_eq_zero_iff] at h
  ext i
  exact h i (Finset.mem_univ i)

def zeroMultiIndexDegLe (g : ℕ) : multiIndexDegLe g 0 := ⟨0, mem_multiIndicesDegreeLe_iff.2 (by rw [a_deg_zero])⟩

instance instUniqueMultiIndexDegLeZero (g : ℕ) : Unique (multiIndexDegLe g 0) where
  default := zeroMultiIndexDegLe g
  uniq K := Subtype.ext (multiIndex_eq_zero_of_totalDegree_le_zero (mem_multiIndicesDegreeLe_iff.1 K.2))

theorem ev_eq_taylorCoeffAt_zero {h : ℕ} (ξ : Fin h → ℂ_[p]) (F : padicIntMvPowerSeries p h) :
    AbsoluteGrothendieck.DeterminantFactorization.ev p ξ F = taylorCoeffAt (fun i => ξ i - 1) (MvPowerSeries.map (rankOneBaseCp p).ι F) 0 := by
  simp [AbsoluteGrothendieck.DeterminantFactorization.ev, AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalPadicIntSeries, taylorCoeffAt, coeff_map]

theorem constantCoeff_shift_eq_taylorCoeffAt {h : ℕ} (ξ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) :
    MvPowerSeries.constantCoeff (shift p ξ f) = taylorCoeffAt (fun i => ξ i - 1) f 0 := by
  show shift p ξ f 0 = _
  unfold shift taylorCoeffAt
  simp

theorem taylorCoeffAt_finset_sum₂ {g : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin g → ℂ_[p]} (hzr : ∀ i, ‖z i‖ ≤ r) {ι : Type}
    (s : Finset ι) (f : ι → MvPowerSeries (Fin g) ℂ_[p]) (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] g r) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (∑ i ∈ s, f i) I = ∑ i ∈ s, taylorCoeffAt z (f i) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorCoeffAt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, taylorCoeffAt_add hr0 hzr (hf a)
      (Subring.sum_mem _ fun x _ => hf x) I, ih]

theorem taylorCoeffAt_C_zero₄ {h : ℕ} (z : Fin h → ℂ_[p]) (a : ℂ_[p]) : taylorCoeffAt z (C a) 0 = a := by
  rw [← monomial_zero_eq_C_apply, taylorCoeffAt_monomial]
  simp

theorem multiIndicesDegreeLe_zero (h : ℕ) : multiIndicesDegreeLe h 0 = {0} := by
  ext I
  rw [mem_multiIndicesDegreeLe_iff, Finset.mem_singleton]
  exact ⟨multiIndex_eq_zero_of_totalDegree_le_zero, fun hI => by rw [hI, a_deg_zero]⟩

def valueAtPointRingHom {h : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (z : Fin h → ℂ_[p]) (hzr : ∀ i, ‖z i‖ ≤ r) :
    padicIntMvPowerSeries p h →+* ℂ_[p] where
  toFun F := taylorCoeffAt z (MvPowerSeries.map (rankOneBaseCp p).ι F) 0
  map_one' := by rw [map_one, ← map_one (MvPowerSeries.C (σ := Fin h) (R := ℂ_[p])), taylorCoeffAt_C_zero₄]
  map_mul' F G := by
    rw [map_mul, taylorCoeffAt_mul hr0 hzr (mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int F))
      (mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int G)), Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton]
  map_zero' := by simp [taylorCoeffAt]
  map_add' F G := by
    rw [map_add, taylorCoeffAt_add hr0 hzr (mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int F))
      (mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int G))]

theorem twistedActionJetMap_order_zero₂ {h R : ℕ} (B : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (z : Fin h → ℂ_[p])
    (ψ : Fin h → padicComplexPowerSeries p h) (y : Fin R × multiIndexDegLe h 0 → ℂ_[p]) (r : Fin R) :
    twistedActionJetMap (k := 0) B z ψ y (r, default) = ∑ l, taylorCoeffAt z (B r l) 0 * y (l, default) := by
  have h0 : (default : multiIndexDegLe h 0).1 = 0 := rfl
  simp only [twistedActionJetMap, LinearMap.coe_mk, AddHom.coe_mk, h0, Finset.HasAntidiagonal.antidiagonal_zero,
    Finset.sum_singleton, a_deg_zero, multiIndicesDegreeLe_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : extendByZeroMultiIndex y l 0 = y (l, default) := by
    unfold extendByZeroMultiIndex
    rw [dif_pos (by rw [multiIndicesDegreeLe_zero]; exact Finset.mem_singleton_self _)]
    rfl
  simp [he]

theorem senOperator_jetMap_order_zero {d e R : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) {ρ : ℝ} (hr0 : 0 < ρ) (z : Fin (d + 1 + e) → ℂ_[p])
    (hzr : ∀ i, ‖z i‖ ≤ ρ) (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (hT : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ρ)
    (y : Fin R × multiIndexDegLe (d + 1 + e) 0 → ℂ_[p]) (r : Fin R) :
    jetOperator c th z 0 T0 y (r, default) = ∑ s, taylorCoeffAt z (T0 r s) 0 * y (s, default) := by
  have hpoly : jetPolynomial z y = fun r => C (y (r, default)) := by
    funext r
    have h0 : (default : multiIndexDegLe (d + 1 + e) 0).1 = 0 := rfl
    simp [jetPolynomial, shiftedMonomial, Fintype.sum_unique, h0]
  have hE : ∀ a : ℂ_[p], senDerivation₂ p d e c th (C a) = 0 := by
    intro a
    simp [senDerivation₂]
  show taylorCoeffAt z (senDerivation₂ p d e c th (jetPolynomial z y r) + (T0.mulVec (jetPolynomial z y)) r) (default : multiIndexDegLe _ 0).1 = _
  have h0 : (default : multiIndexDegLe (d + 1 + e) 0).1 = 0 := rfl
  rw [hpoly, hE, zero_add, h0]
  show taylorCoeffAt z (∑ s, T0 r s * C (y (s, default))) 0 = _
  rw [taylorCoeffAt_finset_sum₂ hr0 hzr _ _ (fun s => Subring.mul_mem _ (hT r s) (MvPowerSeries.isRestricted_C _ _))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm, taylorCoeffAt_C_mul, mul_comm]

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant

