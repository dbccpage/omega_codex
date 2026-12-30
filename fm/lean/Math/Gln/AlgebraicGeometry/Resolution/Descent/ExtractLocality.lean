import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def DescentDef2 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
    (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → CoordinatesDef2 q []

theorem descent_lemma16 : DescentDef2.{u} := by
  intro k _ _ A q hq
  have : AlgebraicGeometry.Smooth q := hq
  exact coordinates_lemma29 q

theorem hasProperCenters_embeddedRuleOfPrinc (A : PrincAlg.{u}) (h : ChartExtractionWorks A) :
    (embeddedRuleOfPrinc A h).HasProperCenters := by
  intro k _ _ Y p _ _ _ _ D i hi
  have hi' : i < ((D.toChartSetup A).rawSeq (h k Y p D)).prune.length := hi
  exact BlowupSeq.prune_center_ne_top _ hi'

theorem toAffineRule_embeddedRuleOfPrinc (A : PrincAlg.{u}) (h : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hw : ExtractionWorks A hemb hsnc hsm) :
    (embeddedRuleOfPrinc A h).toAffineRule (affineSpaceSelection hemb hsnc hsm) =
      extractedAffineRule A hemb hsnc hsm hw := by
  funext k _ _ Y p _ _ _ _
  rw [EmbeddedRule.toAffineRule_apply, affineSpaceSelection_apply]
  exact embeddedRuleOfPrinc_affineSpaceChart A h hemb hsnc hsm hw k Y p

end Hironaka

end
