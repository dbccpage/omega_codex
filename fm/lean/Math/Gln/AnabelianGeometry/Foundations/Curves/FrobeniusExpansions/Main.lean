import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzeroToPoints
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.MatrixEntries

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.G.TwistCoefficients PadicSections.G.TwistMatrixCoefficients PadicSections.G.TwistMatrixEntry

theorem hTw_holds : TwistedDetNeZero := by
  intro k F _ _ _ _ p _ _ _ g _ _ _ B _ t _ b c gb a hD u ah hco hM hN
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  choose d hd using fun j => IsAlgClosed.exists_pow_nat_eq (c j) hp0
  apply hM
  have hK : ∀ r j (s : Fin (p - 1)) M0, a r j (p * M0 + ((s : ℕ) + 1)) =
      (∑ s' : Fin (p - 1), gam (d j) ((s' : ℕ) + 1) ((s : ℕ) + 1) * ah r j s' M0) ^ p :=
    fun r j s M0 => kf p (hd j) (hD.2.2.1 j) (gb r) (u r) (hco.1 r) (a r j) (hD.2.2.2.2.2.2 r j)
      (ah r j) (fun s => hco.2 r j s) s M0
  rw [entry p g d a ah hK, ← RingHom.map_det, Matrix.det_mul, hN, zero_mul, map_zero]

end G
end PadicSections
