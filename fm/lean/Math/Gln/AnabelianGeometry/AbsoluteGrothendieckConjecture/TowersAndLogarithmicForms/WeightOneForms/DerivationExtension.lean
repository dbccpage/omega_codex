import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.LinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_derivation_extension_of_isSeparable {k M K : Type} [Field k] [Field M] [Field K] [Algebra k M] [Algebra M K] [Algebra k K]
    [IsScalarTower k M K] [Algebra.IsSeparable M K] (d : Derivation k M M) :
    ∃ D : Derivation k K K, ∀ z : M, D (algebraMap M K z) = algebraMap M K (d z) := by
  have : Algebra.FormallyEtale M K := Algebra.FormallyEtale.of_isSeparable M K
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale k M K
  let l : Ω[M⁄k] →ₗ[M] K := (Algebra.linearMap M K).comp d.liftKaehlerDifferential
  refine ⟨(hb.lift l).compDer (KaehlerDifferential.D k K), fun z => ?_⟩
  show hb.lift l (KaehlerDifferential.D k K (algebraMap M K z)) = _
  rw [← KaehlerDifferential.map_D k k M K, hb.lift_eq]
  simp [l]

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
