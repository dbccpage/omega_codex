import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.FromEndStatements
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.CMPointFrame
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Main
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
namespace MiddleDegreeVanishing
theorem pack_of (hV : MiddleDegreeVanishing.SG.WeakLefschetzDataAtPrincipalLevels) (h4 : ∀ (p : ℕ) [Fact p.Prime], EtaleDuality.ProjectiveCorrespondenceStatement (ZMod p) p) : Pack :=
  packOf complex_uniformisation locEnd (isCorrU_of HeckeCorrespondence.Done.objAt') hV MiddleDegreeVanishing.SG.Done.shEx HeckeCorrespondence.Done.corLoc HeckeCorrespondence.Done.cjPts' HeckeCorrespondence.Done.cjEt'
    HeckeCorrespondence.Done.objAt' HeckeCorrespondence.cloPts (HeckeCorrespondence.Done.ordAll' existsCMPoint_holds orb_holds₃ locEnd UniformisedCompactification.cmpAll traitQ) traitQ UniformisedCompactification.cmpAll fun p _ => by
    have := IdealConjugateAction.coefZMod p
    exact ⟨EtaleDuality.mainS _ _, injOfOf p (h4 p)⟩
theorem vanishing_of_weakLefschetz_of_cohomVanishing (hV : MiddleDegreeVanishing.SG.WeakLefschetzDataAtPrincipalLevels) (h4 : ∀ (p : ℕ) [Fact p.Prime], EtaleDuality.ProjectiveCorrespondenceStatement (ZMod p) p)
    (hH : ∀ (p : ℕ) [Fact p.Prime], CohomVanishingAlgClosedBase (ZMod p) p) (hB : UniformisedCohomology.Main) : Van :=
  vanOf2 corrCpt orbFinAll (pack_of hV h4) hH hB actPush actLoc hsLevel simKer heckeActionOnGroupCohomology_holds sumFib coefCh unitaryLevelProductDecomposition_holds orbFin
end MiddleDegreeVanishing
