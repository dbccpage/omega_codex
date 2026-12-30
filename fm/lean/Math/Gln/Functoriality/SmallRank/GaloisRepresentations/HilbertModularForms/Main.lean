import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.Main
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.Main
namespace HilbertGaloisRepresentation
theorem g1 : A.GaloisRepSupercuspidalPlace ∧ A.GaloisRepSteinbergPlace := D.g1 LocalLanglandsCorrespondence.Top.coh TwistedShimuraGeometry.shVar
theorem galU : A.UnitaryGaloisCompatibilityAwayFromL := galU_of_shimuraVariety TwistedShimuraGeometry.shVar
theorem crisU : A.UnitaryGaloisRepCrystalline := crisU_of_shimuraVariety TwistedShimuraGeometry.shVar
theorem main : Main := main_of_shimuraVariety TwistedShimuraGeometry.shVar
end HilbertGaloisRepresentation
