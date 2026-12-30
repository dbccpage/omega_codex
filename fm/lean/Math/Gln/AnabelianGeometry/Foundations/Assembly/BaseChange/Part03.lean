import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
import Gln.AnabelianGeometry.Foundations.GroupTheory.OrbitSums.Main
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Eigenvalues
import Gln.AnabelianGeometry.Foundations.Combinatorics.SubmoduleMobius.SubspaceSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwoLegs
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwistedFrobenius
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.SumClosureProperties
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.WeightData
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Counting
import Gln.AnabelianGeometry.Foundations.Combinatorics.SubmoduleMobius.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitCounting.OrbitStabilizerVolume
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.NormClassComparison
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.Rotation
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Irreducibility
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part03
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part04
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitCounting.AbstractTraceFormula
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.RiemannRoch
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.HermiteNormalForm.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.Points
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.RestrictionOfSystems
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Reciprocity
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Lifting
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TrivialCharacter
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.Independence
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.Orthogonality
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.Part01
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem kt_of_nrm_fl_ah_fSup_diag (v : OrbitVolumeFormula) (pr : RestrictedProductOrbitSum) (w : FunctionFieldLFunctionRoots.WeilDifferentialExists) (la : LocalSystemEquidistribution.Lan) (l : Lo.Nrm) (z : Lo.ZMu) (fl : SymmetricFunctionAlgebra.PosetMoebiusVanishing) (ah : DworkTheory.ArtinHasseSplitting)
    (s : CuspFormsFiniteSupport) (d : Diag) (g0 : B2.G0) (g : B2.G1) (y : B2.LocalZetaHeckeIdentity) (rr : B2.RiemannRochForAdelicFamily) (c : B2.FiniteCuspDataOfLevel) (t : B2.CuspFormTwistsAndAdjoints) : BaseChangeHypotheses₂ := by
  have e := constant_extension_holds
  obtain ⟨e1, b, n, np, n1, ng, et, o, fp⟩ := baseChangeImplications_one_of_norm la l
  replace e1 := e1 e
  replace b := b e
  replace n := n e
  replace ng := ng e b (n1 e e1 (np e))
  replace et := et l e b n
  replace o := o l e b n et
  replace fp := fp e b
  obtain ⟨l0, l1, l2, l3⟩ := baseChangeImplications_two_holds l e b n o et
  have ge := baseChangeImplications_three_holds.1 groupoid_sum_holds v pr e b n o fp
  have h := hecke_properties_of_premises z subspace_moebius_sum_holds g y
  have wl := localWeightCharacters_of_premises e b
  have tl := spectralTwoLegs_of_premises e b h
  have tf := spectralTwistedFrobenius_of_premises e
  obtain ⟨s0, s1, -⟩ := baseChangeImplications_five_of_twist c t z g y
  obtain ⟨pt, wn, wr, af, bn, c1, c2, mp⟩ := baseChange_statement_of_premise w
  have k := character_sum_closure_holds
  exact ⟨w, e, e1, k, pt e, exists_weightData_of_premises g e b, wl, h,
    distinctLegsCount_of_twistedTraceComparison e l0 l2 (l3 fl lattice_moebius_inversion subspace_moebius_sum_holds orbitSumFreeComplement_holds) (twistedTraceComparison_of_premises e n ng o l1 ge fp) wl tl,
    rotation_of_premises groupoid_sum_holds e n ge fp h tl, charpoly_irreducible_of_liftedWeights e n b (liftedWeights_one_of_traceFormula e b wl tf) liftedWeights_two_holds (liftedWeights_three_of_traceFormula e tf) (liftedWeights_four_of_traceFormula e b wl tf),
    s0 s groupoid_sum_holds trace_formula_statement e fp h, (s1 s d e h).1, (s1 s d e h).2,
    c1 groupoid_sum_holds (riemannRochDualLattice_of_riemannRoch g0 rr) e e1 b h fp (bn e e1 b),
    c2 hermite_normal_form_holds k e e1 (pt e) (af e e1) (wr k e b (pt e) wl (wn ah k e (pt e))), mp h fp⟩
theorem base_change_of_reciprocity (kt : BaseChangeHypotheses₂) (sc : MapsToCuspFormsBothSides) (cs : SatakeTypeRealization) (r : RankinSelbergForAll) (o : HOrth2) (x : B2.ChartPointsAndPlaces) (rc : ProductFormulaTraceTheory.Rec) : BaseChangeForAll :=
  have p := constantExtensionPoints_of_premises constant_extension_holds
  have b := restrictionOfSystems_of_reciprocity constant_extension_holds p (constantExtension_reciprocity_of_productFormula rc)
  base_change_of_components r p (spectralSide_trivialCharacter_of_multiplicityOne kt independence_holds sc cs (orthogonality_of_rankinSelberg_of_premises r o x) b) b (spectralSide_lemma_of_reciprocity constant_extension_holds p (constantExtension_reciprocity_of_productFormula rc))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
