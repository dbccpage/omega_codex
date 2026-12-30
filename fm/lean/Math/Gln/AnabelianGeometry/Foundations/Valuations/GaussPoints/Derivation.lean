import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.GaussPointDerivation
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR

variable {l n : ℕ} {F : Type} [Field F] {a : Fin n → Option F}

def toDer (D : MarkedLineTower l a → MarkedLineTower l a) (hD : IsDerivationInT D) : Derivation F (MarkedLineTower l a) (MarkedLineTower l a) :=
  Derivation.mk' { toFun := D
                   map_add' := fun y z => (hD.1 y z).1
                   map_smul' := fun c z => by
                     rw [Algebra.smul_def, (hD.1 _ z).2, RingHom.id_apply, Algebra.smul_def]
                     rw [show algebraMap F (MarkedLineTower l a) c = cM l a c from rfl, hD.2.1 c]
                     ring }
    (fun y z => by
      show D (y * z) = y • D z + z • D y
      rw [(hD.1 y z).2, smul_eq_mul, smul_eq_mul])

theorem toDer_apply (D : MarkedLineTower l a → MarkedLineTower l a) (hD : IsDerivationInT D) (z : MarkedLineTower l a) : toDer D hD z = D z := rfl

theorem toDer_t (D : MarkedLineTower l a → MarkedLineTower l a) (hD : IsDerivationInT D) : toDer D hD (tM l a) = 1 := hD.2.2

theorem der_aeval (D : MarkedLineTower l a → MarkedLineTower l a) (hD : IsDerivationInT D) (P : Polynomial F) :
    D (Polynomial.aeval (tM l a) P) = Polynomial.aeval (tM l a) P.derivative := by
  rw [← toDer_apply D hD, Derivation.map_aeval, toDer_t, smul_eq_mul, mul_one]

theorem ay_aeval [Fact l.Prime] (D : MarkedLineTower l a → MarkedLineTower l a) (hD : IsDerivationInT D) (v : AbsoluteValue (MarkedLineTower l a) ℝ)
    (P : Polynomial F) : IsPolynomialLimitWithDerivative (tM l a) (toDer D hD) v (Polynomial.aeval (tM l a) P) := by
  intro ε hε
  refine ⟨P, ?_, ?_⟩
  · rw [sub_self, map_zero]; exact hε.le
  · rw [toDer_apply, der_aeval D hD, sub_self, map_zero]; exact hε.le

end PadicSections.G.GaussPointDerivation
