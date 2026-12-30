import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section

theorem pt_alg_trans {CC : Type} [NontriviallyNormedField CC] (K : Subfield CC) (T : Set CC)
    (hT : ∀ t ∈ T, isAlgebraicOverSubfield K t) {s : CC} (hs : isAlgebraicOverSubfield (Subfield.closure ((K : Set CC) ∪ T)) s) :
    isAlgebraicOverSubfield K s := by
  classical
  let E := IntermediateField.adjoin K T
  haveI : Algebra.IsAlgebraic K E :=
    IntermediateField.isAlgebraic_adjoin fun t ht => isAlgebraicOverSubfield_iff_isIntegral.mp (hT t ht)
  have hrange : Set.range (algebraMap K CC) = (K : Set CC) :=
    Set.ext fun c => ⟨by rintro ⟨c, rfl⟩; exact c.2, fun h => ⟨⟨c, h⟩, rfl⟩⟩
  have hET : ∀ c, c ∈ Subfield.closure ((K : Set CC) ∪ T) → c ∈ E := by
    intro c hc
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield, hrange]
    exact hc
  obtain ⟨q, hq0, hqK, hqs⟩ := hs
  have hl : q ∈ Polynomial.lifts (algebraMap E CC) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun n => ⟨⟨_, hET _ (hqK n)⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hl
  have hint : IsIntegral E s := IsAlgebraic.isIntegral ⟨q', fun h => hq0 (by rw [← hq', h, Polynomial.map_zero]),
    by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq']; exact hqs⟩
  exact isAlgebraicOverSubfield_iff_isIntegral.mpr (isIntegral_trans s hint)

theorem pt_mem_of_alg {CC : Type} [NontriviallyNormedField CC] (C : Subfield CC) (hC : IsAlgClosed C)
    {s : CC} (h : isAlgebraicOverSubfield C s) : s ∈ C := by
  haveI := hC
  haveI : Algebra.IsAlgebraic C (IntermediateField.adjoin C ({s} : Set CC)) :=
    IntermediateField.isAlgebraic_adjoin_simple (isAlgebraicOverSubfield_iff_isIntegral.mp h)
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin C ({s} : Set CC))
  have hs : s ∈ IntermediateField.adjoin C ({s} : Set CC) := IntermediateField.mem_adjoin_simple_self C s
  rw [hb, IntermediateField.mem_bot] at hs
  obtain ⟨c, rfl⟩ := hs
  exact c.2

end
end AbsoluteGrothendieck.TowerFormsPoints.PT
