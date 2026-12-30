import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivarianceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.MarkedGroupStatement

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SenBundleRestrictionSplits : Prop := ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G), W4Norm S → S.sDom →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (D : senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
      (N : leafBundle S L Y), leafBundleRealizesSenData D C C' N → leafBundleDecomposes N →
    ∃ ξ : Fin S.g → PowerSeries Fr.Cp, (∀ i, PowerSeries.constantCoeff (ξ i) = 0) ∧
      MvPowerSeries.subst ξ Y.sF = (PowerSeries.X : PowerSeries Fr.Cp) ∧
      (∀ l, MvPowerSeries.subst ξ (Y.uF l) = (0 : PowerSeries Fr.Cp)) ∧
      (∀ a : Fin S.h → ℤ_[p], MvPowerSeries.subst ξ (Y.ua (toV p a)) = es (S.be (toV p a))) ∧
      ∃ x w, Split p (fun a : Fin S.h → ℤ_[p] => S.be (toV p a))
        (D.T.map fun f => (MvPowerSeries.subst ξ f : PowerSeries Fr.Cp)) x w

end
end AbsoluteGrothendieck.W71
