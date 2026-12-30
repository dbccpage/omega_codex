import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Convergence
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.BlockContinuation
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.SchurComplement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.ConeSections
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.CoefficientsBySections
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Convergence
import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.CauchyContinuation
import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.GammaBounds
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.StripBounds
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TateFactorIdentities
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerInjectivity
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HeightIntegrability
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
namespace UnitaryWhittaker.A
theorem famK : ArchimedeanWhittakerTheory.R.SectionKernelFamily₂ := famK_of_blockJacquetIntegralOfParity ArchimedeanWhittakerTheory.Ker.kerT ArchimedeanWhittakerTheory.Jac.jacquetIntegral_converges_in_cone ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.jacquetIntegral_injective jac0_holds jacquetIntegral_block nzb
theorem famC : ArchimedeanWhittakerTheory.R.TemperedCuspFormFamily := coefficientFamily_of_jacquet ArchimedeanWhittakerTheory.Ker.kerT ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.injC ArchimedeanWhittakerTheory.Jac.jacquetIntegral_converges_in_cone ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.jacquetIntegral_injective jac0_holds jacquetIntegral_block nzb
theorem archB2_of (h : ArchimedeanWhittakerTheory.R.FEs) : ArchB2 := archimedeanZeta_of_families h famK famC absolute_convergence_holds continuation_link_holds trueLFactor_aux_holds
theorem archB2 : ArchB2 := archB2_of ArchimedeanWhittakerTheory.functional_equations
theorem archR2 : ArchR2 := (archimedean_real_and_complex archB2 RankinSelbergTheory.Main.gj0).1
theorem archC2 : ArchC2 := (archimedean_real_and_complex archB2 RankinSelbergTheory.Main.gj0).2
theorem archR' : ArchimedeanWhittakerTheory.R.RealArchimedeanFactorCodiscrete := fun k _ _ m n l z α ω a b c d e f =>
  let ⟨𝒲, c, h0, h1, h2⟩ := archR2 k m n l z α ω a b c d e f
  ⟨𝒲, c, h0, h1, fun ρ e' u' l' z' x y w => let ⟨g, g1, _, g3⟩ := h2 ρ e' u' l' z' x y w; ⟨g, g1, g3⟩⟩
theorem archC' : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete := fun k _ _ n l z α ω a c d e f =>
  let ⟨𝒲, c, h0, h1, h2⟩ := archC2 k n l z α ω a c d e f
  ⟨𝒲, c, h0, h1, fun ρ e' u' l' z' x y w => let ⟨g, g1, _, g3⟩ := h2 ρ e' u' l' z' x y w; ⟨g, g1, g3⟩⟩
end UnitaryWhittaker.A
