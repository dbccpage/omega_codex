import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.MultiplicativeHaarMeasure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.HardyLittlewoodSobolev
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.SingleLineBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.HolderConverse
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Convolution
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.AllVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.UnipotentMeasures
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.BigCellMeasure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.SpecialLinearHaarMeasure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.SimpleRootIntertwiner
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.GindikinKarpelevich
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.HerzMajorant
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.LongElementBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.ConditionalDensities
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.SpecialLinearInequality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.CuspFormCoefficient
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Main
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.MultOne

theorem kunzeStein : Local := fun _ _ _ _ _ _ _ _ L _ =>
  have l := line L
  have h := herz_majorant L l (uni L) (lu L)
  have f := flag L (step L (hls L l dual)) (uni L) (word_factorisation_of_root_factorisation L (root L l)) h
  ks L (sl L l (lu L)) (root L l) h f (cond L l (uni L) (root L l) f)

theorem allCoefficients : St_allA := all (conv dual)

theorem formItself : End := end_of allCoefficients kunzeStein fun _ _ _ _ _ hn => ⟨inv hn, s_perp hn, bipolarKernelExistence_holds hn, s_vecs hn, hilbertSpaceRealization hn, (s_main hn).2⟩
end GeneralLinearForms.KunzeStein
