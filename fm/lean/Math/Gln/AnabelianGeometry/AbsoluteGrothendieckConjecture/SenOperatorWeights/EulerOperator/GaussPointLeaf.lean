import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m g : ℕ}

def eulerFractionAddHom {CC : Type} [NontriviallyNormedField CC] (w : Fin (m + 1) → ℤ) : LeafSeriesFractionField m CC →+ LeafSeriesFractionField m CC :=
  AddMonoidHom.mk' (EulerDerivationFractionField w) (fractionEuler_add w)

theorem eulerFractionAddHom_apply {CC : Type} [NontriviallyNormedField CC] (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) :
    eulerFractionAddHom w x = EulerDerivationFractionField w x := rfl

theorem fractionEuler_intCast {CC : Type} [NontriviallyNormedField CC] (w : Fin (m + 1) → ℤ) (n : ℤ) :
    EulerDerivationFractionField w (n : LeafSeriesFractionField m CC) = 0 := by
  simpa using fractionEuler_C (m := m) w (n : CC)

theorem iso_gammaK_fractionEuler_comm {CC : Type} [NontriviallyNormedField CC] {h R f : ℕ} {L : LeafModule₂ p CC m h R f} (y : L.Iso)
    (x : LeafSeriesFractionField m CC) : y.γK (EulerDerivationFractionField L.w x) = EulerDerivationFractionField L.w (y.γK x) :=
  fractionEuler_comm_of_extends_twist L.w (y.γ : CC →+* CC) y.u (y.γK : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC) y.γK_eq x

variable (M : Dat p) {G : GaussField₂ p g} {c : Fin g → Fin M.h → ℂ_[p]} {b : Fin m → Fin M.h → ℂ_[p]} {w : Fin m → ℤ}

theorem leafCompatibility_at_point (hP : M.IsPt c b w) : leafCompatibility (M.at' G c b w) := leafCompatibility_leafModule M (pt_tan M hP)

theorem at_finrank (hP : M.IsPt c b w) : Module.finrank (LeafSeriesFractionField m G.CC) (M.at' G c b w).W1 = M.n + 1 :=
  finrank_leafModule_W1 M (pt_tan M hP)

theorem leafCompatibility_ln (hP : M.IsPt c (Fin.elim0 : Fin 0 → Fin M.h → ℂ_[p]) Fin.elim0) : leafCompatibility (M.ln G c) :=
  leafCompatibility_at_point M hP

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
