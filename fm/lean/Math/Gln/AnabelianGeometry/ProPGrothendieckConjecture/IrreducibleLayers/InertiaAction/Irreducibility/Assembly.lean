import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.FaithfulQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.InductionFromOpenSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.Translates.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.TranslatedSeriesMain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.PrimitiveMultiple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.CentralModuloSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.QuadraticPolynomials
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.InvariantFormMain

namespace ProPGrothendieck.IR.LogKillsPowerClasses
theorem g0_holds : J2.G0 := fun p _ g X D hp fr gl => (v0_of (s0_of inductionFromOpenSubgroup_holds) p g X D hp fr gl).2
theorem g2_of (v1 : V1) : J2.G2 := fun p _ g X D hp fr gl U V => by
  have g2 : 2 ≤ g := by have := X.hy; omega
  obtain ⟨O, a, b, c, d⟩ := (v0_of (s0_of inductionFromOpenSubgroup_holds) p g X D hp fr gl).1
  obtain ⟨⟨O', a', b', c', d'⟩, e⟩ := v1 p g 0 X D O hp g2 fr.2.1 a zero_le_one b U c d
  exact ⟨e, (v1 p g 1 U.fo _ O' hp g2 (u0_holds p g 0 X D O hp g2 fr.2.1 a zero_le_one b U).1 a' le_rfl b' V c' d').2⟩
theorem d_of (i : UV → FX → FreeFoxMatrixProducts → FreeIrreducibleIffGram → TA → LayerFreeFaithfulOnHomology → U0 → ClassWithResidueExists → IC → I1) : (UV ∧ FX ∧ FreeFoxMatrixStatement ∧ FreeFoxMatrixProducts ∧ FreeIrreducibleIffGram ∧ F3) ∧ R1 ∧ FreeTranslateGramDetStatement ∧ T2 ∧ FreeLayerIrreducibilityStatement → J2.G2 := fun ⟨⟨uv, fx, jm, kb, gi, f3⟩, r1, ni, t2, vg⟩ =>
  g2_of (v1_of uv layerFreeFaithfulOnHomology_holds vg (s1_of uv fx jm kb inductionFromOpenSubgroup_holds layerFreeFaithfulOnHomology_holds r1 ni) u0_holds
    (i uv fx kb gi inductionFromOpenSubgroup_holds layerFreeFaithfulOnHomology_holds u0_holds (classWithResidueExists_of_foxMatrix uv fx jm kb layerFreeFaithfulOnHomology_holds) (condition_of_hypotheses fx jm kb f3 dualModulesReduction_holds)) (n1_of uv layerFreeFaithfulOnHomology_holds t2 u0_holds c1_holds))
end ProPGrothendieck.IR.LogKillsPowerClasses
