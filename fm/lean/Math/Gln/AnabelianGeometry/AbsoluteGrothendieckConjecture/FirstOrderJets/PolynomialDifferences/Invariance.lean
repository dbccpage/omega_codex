import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.Invariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.CosetStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.OrderOneCase
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tgt_inv_of (hpolyDiffFiniteDim : PolyDifferenceFiniteDim p) (hWT : WeightVectorIsEigenvector p) : InvarianceStep p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC T hT V hN hV e he
  classical
  have hp : p ≠ 2 := hC.1.1
  have hA : isJointlyContinuousAction p H0 F ρ := hC.1.2.2.2.2.1
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hC.1.2.1
  obtain ⟨K, hKo, -, hK⟩ := tgt_grp p ρ hA hH0 V hV
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  let _ := Fintype.ofFinite (F ⧸ V)
  let ind : F ⧸ V → F → ℂ_[p] := fun c y => if (y : F ⧸ V) = c then 1 else 0
  have hinv : ∀ c, ∀ v ∈ V, ∀ y, ind c (v * y) = ind c y := by
    intro c v hv y
    have h : ((v * y : F) : F ⧸ V) = (y : F ⧸ V) := by
      rw [QuotientGroup.eq]
      have h1 := hN.conj_mem _ (V.inv_mem hv) y⁻¹
      simpa [mul_assoc] using h1
    simp only [ind, h]
  have hT0 : ∀ c, T (ind c) = 0 := by
    intro c
    have hc := tgt_cont p V hV (ind c) (hinv c)
    obtain ⟨hF, -⟩ := (hpolyDiffFiniteDim H0 F ρ hC T hT V hN hV 1).1 (ind c) (mem_Pol_one_of_left_invariant p V (ind c) (hinv c) hc)
    have hw : WtA p (ac p ρ) K 0 (ind c) := by
      intro σ hσ y
      have h1 : ind c (ac p ρ σ y) = ind c y := by
        simpa using hinv c _ (hK σ hσ y) y
      rw [h1, chiPow_zero, one_mul]
      simp only [ind]
      split_ifs
      · exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).symm
      · exact (map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).symm
    rw [hWT hp F (ac p ρ) T hT (ind c) hF K 0 hKo hw]
    simp
  have he' : e = ∑ c, e c.out • ind c := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul V y
    rw [hw]
    have h2 : e (y * w) = e y := by simpa [mul_assoc] using he _ (hN.conj_mem _ w.2 y) y
    exact h2.symm
  rw [he', map_sum]
  simp [hT0]

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
