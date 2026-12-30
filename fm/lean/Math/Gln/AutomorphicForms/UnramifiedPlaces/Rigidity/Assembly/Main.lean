import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.FromSteps
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Levels.NormTwists
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Conclusion
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.HeckeOperators.Weights
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Levels.SupBound
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Spectrum.HilbertPeterssonProduct
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Spectrum.CuspFormClasses
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Spectrum.Decomposition
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.EisensteinUnfolding
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.PoissonSiegelParseval
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.Horospheres
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.TestVectors.AnalyticNewvectors
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.RankinSelberg
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.PowerSeries
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.KernelEulerProduct
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.GaussSums
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.Fourier
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.Continuation
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.MellinBound
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.GeometricSide
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.PoincareSeries.Component
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.TestVectors.TestKernels
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.PoincareSeries.TestFunction
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.DualLatticeShortVectorBound
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.HeckeOperators.UnramifiedFactor
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.TestVectors.NormalVectors
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Kuznetsov.MainTerm
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.LastRow.Coefficients
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Kuznetsov.SpectralSide

namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity

theorem s_rigid : Rigid := fun U =>
  have cl := s_class U
  have dec := s_dec peterssonConvolutionStatement_holds cl
  have sob := sobolev_bound_of_hilbert peterssonConvolutionStatement_holds
  have proj := s_proj peterssonConvolutionStatement_holds cl
  have mira := mirabolicUnfolding_of_petersson peterssonConvolutionStatement_holds
  have euler := s_euler godementJacquetKernelStatement_holds s_ker
  have component := s_component s_local peterssonConvolutionStatement_holds cl dec proj (s_normal s_local peterssonConvolutionStatement_holds cl (s_apart peterssonConvolutionStatement_holds mira s_poisson parseval_holds))
  have main := s_main s_local peterssonConvolutionStatement_holds cl s_only (s_hecke s_local godementJacquetKernelStatement_holds s_wNormal s_wMain) component (s_nonzero s_local cl godementJacquetKernelStatement_holds s_ker)
  have trace := s_trace peterssonConvolutionStatement_holds dec proj (s_series s_local) (s_major s_local peterssonConvolutionStatement_holds (poincareSeriesProperty_of_hilbert peterssonConvolutionStatement_holds)) main
    (s_factor s_local cl godementJacquetKernelStatement_holds euler (s_unram s_local godementJacquetKernelStatement_holds s_wUnram)) (s_kuznetsov s_local peterssonConvolutionStatement_holds sob cl dec s_ker s_only (s_row s_local peterssonConvolutionStatement_holds cl godementJacquetKernelStatement_holds))
  have continued := s_continued s_local peterssonConvolutionStatement_holds sob cl godementJacquetKernelStatement_holds s_ker euler (s_tamagawaFormula s_local cl godementJacquetKernelStatement_holds) (s_gauss s_local peterssonConvolutionStatement_holds cl godementJacquetKernelStatement_holds) (s_low s_local cl)
    (s_infty s_local peterssonConvolutionStatement_holds cl) (s_fourier peterssonConvolutionStatement_holds)
  rigid_of s_local cl (s_convex s_local peterssonConvolutionStatement_holds cl (s_horo peterssonConvolutionStatement_holds mira s_poisson) parseval_holds (s_vec U s_local cl)) (s_mellin peterssonConvolutionStatement_holds cl (s_dense peterssonConvolutionStatement_holds cl) s_ker)
    (s_geometric peterssonConvolutionStatement_holds s_ker) (s_seed s_local peterssonConvolutionStatement_holds cl (s_kirillov s_local)) trace (s_shift godementJacquetKernelStatement_holds) (s_flat s_local peterssonConvolutionStatement_holds cl) continued (testKernels_exist s_local peterssonConvolutionStatement_holds cl) s_end U

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
