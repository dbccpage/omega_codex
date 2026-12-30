import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.DualRepresentation
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightVectorSpan
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def standardPairingCoeff (I : Type) [DecidableEq I] : Unit → I → I → ℤ := fun _ i j => if i = j then 1 else 0

theorem standardPairingCoeff_bil {I : Type} [Fintype I] [DecidableEq I] (x y : I → ℂ_[p]) (u : Unit) :
    AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_bil p (standardPairingCoeff I) x y u = ∑ i, x i * y i := by
  simp [AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_bil, standardPairingCoeff]

theorem dualMatrixRep_der {I : Type} [Fintype I] [DecidableEq I] (hp : p ≠ 2) (H1 : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hB : isContinuousPadicRep p H1 B) (hΘ : isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ) :
    isSenDerivMatrix p H1 (repMatrixComplexPadic p (dualMatrixRep p B)) (fun a b => -Θ b a) := by
  obtain ⟨Θ2, h2⟩ := continuousRep_has_derivative (p := p) I H1 (dualMatrixRep p B) hp hH1 (dualMatrixRep_rep p hB)
  let B3 : padicInertiaSubgroup p → Matrix Unit Unit ℤ_[p] := fun _ => 1
  have h3r : isContinuousPadicRep p H1 B3 :=
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun n => Filter.Eventually.of_forall fun σ _ i j => by simp [B3]⟩
  obtain ⟨Θ3, h3⟩ := continuousRep_has_derivative (p := p) Unit H1 B3 hp hH1 h3r
  have h30 : Θ3 () () = 0 := by
    have hd := AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_fixed p H1 H1 B3 hH1 le_rfl (fun _ => 1) (fun σ _ i => by simp [B3])
    have := congrFun (h3.1 _ _ (tendsto_cofinite_zero_of_finite p _) hd) ()
    simpa [infiniteMatrixMulVec, tsum_fintype] using this.symm
  have hM : ∀ σ ∈ H1, ∀ (x y : I → ℂ_[p]),
      infiniteMatrixMulVec p (repMatrixComplexPadic p B3 σ) (AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_bil p (standardPairingCoeff I) x y) =
        AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_bil p (standardPairingCoeff I) (infiniteMatrixMulVec p (repMatrixComplexPadic p B σ) x)
          (infiniteMatrixMulVec p (repMatrixComplexPadic p (dualMatrixRep p B) σ) y) := by
    intro σ hσ x y
    funext u
    rw [standardPairingCoeff_bil]
    have hNM : (B σ⁻¹).map (padicIntToComplexPadic p) * (B σ).map (padicIntToComplexPadic p) = 1 := by
      rw [← Matrix.map_mul, isContinuousPadicRep_inv_mul_self p hB hσ, Matrix.map_one _ (map_zero _) (map_one _)]
    have := pairing_mulVec_inv_transpose p ((B σ).map (padicIntToComplexPadic p)) ((B σ⁻¹).map (padicIntToComplexPadic p)) hNM x y
    simp only [Matrix.map_apply] at this
    simp only [AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra.app_eq, repMatrixComplexPadic, dualMatrixRep, Matrix.transpose_apply, B3, standardPairingCoeff_bil]
    rw [this]
    simp
  have key := fun x y => AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_rule p H1 H1 H1 H1 (repMatrixComplexPadic p B) (repMatrixComplexPadic p (dualMatrixRep p B))
    (repMatrixComplexPadic p B3) (standardPairingCoeff I) Θ Θ2 Θ3 hH1 le_rfl hM hΘ h2 h3 x y
  have hΘ2 : Θ2 = fun a b => -Θ b a := by
    funext a b
    have := congrFun (key (Pi.single a 1) (Pi.single b 1)) ()
    have h30' : ∀ u v : Unit, Θ3 u v = 0 := fun u v => by cases u; cases v; exact h30
    simp only [Pi.add_apply, standardPairingCoeff_bil, AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra.app_eq, h30', zero_mul, Finset.sum_const_zero] at this
    simp [Pi.single_apply] at this
    linear_combination -this
  rw [← hΘ2]
  exact h2
