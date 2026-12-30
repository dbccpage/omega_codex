import Gln.Functoriality.SmallRank.Assembly.CMFields.ArchimedeanReduction
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Main02
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TateFactorIdentities
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicTensorProduct
theorem archB_of (h : UnitaryWhittaker.A.ArchB2) : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := fun K _ _ n e l k c α ω h1 h2 h3 h4 h5 h6 h7 =>
  let ⟨W, f, H⟩ := h K n e l k c α ω h1 h2 h3 h4 h5 h6 h7
  ⟨W, f, fun ρ u t => let ⟨e', u', l', z', g, a, b, d, _⟩ := H ρ u t; ⟨e', u', l', z', g, a, b, d⟩⟩
theorem archC_of (h : UnitaryWhittaker.A.ArchC2) : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete := fun k _ _ n l z α ω h1 h2 h3 h4 h5 =>
  let ⟨W, c, c0, f, H⟩ := h k n l z α ω h1 h2 h3 h4 h5
  ⟨W, c, c0, f, fun ρ e' u' l' z' u t i => let ⟨g, a, _, b⟩ := H ρ e' u' l' z' u t i; ⟨g, a, b⟩⟩
theorem archR_of (h : UnitaryWhittaker.A.ArchR2) : ArchimedeanWhittakerTheory.R.RealArchimedeanFactorCodiscrete := fun k _ _ m n l z α ω h0 h1 h2 h3 h4 h5 =>
  let ⟨W, c, c0, f, H⟩ := h k m n l z α ω h0 h1 h2 h3 h4 h5
  ⟨W, c, c0, f, fun ρ e' u' l' z' u t i => let ⟨g, a, _, b⟩ := H ρ e' u' l' z' u t i; ⟨g, a, b⟩⟩
structure Open : Prop where
  core : Core
  gal : PolarisedDeformation.GaloisRepresentationAtSplitPlace
  tt2 : CMBaseChange.ParahoricTensorTransfer
  bt2 : CMBaseChange.BaseChangeForTwistsUniform
  nv : UnitaryWhittaker.NonVanS
  mb : ArchimedeanWhittakerTheory.MbX
  ab : UnitaryWhittaker.A.ArchB2
namespace Open
variable (O : Open)
include O
theorem op4 : ArchimedeanReductionHypotheses := ⟨O.core, O.gal, O.tt2, O.bt2, O.nv, O.mb, archC_of (UnitaryWhittaker.archimedean_real_and_complex O.ab RankinSelbergTheory.Main.gj0).2,
  archR_of (UnitaryWhittaker.archimedean_real_and_complex O.ab RankinSelbergTheory.Main.gj0).1⟩
theorem aiW : WeakInductionRealOrCM := weak_induction_real_or_cm O.core.gl O.op4.op3.c16 O.op4.op1.bcN O.op4.op1.dn3 v4
theorem bcW : WeakBaseChangeRealOrCM := weak_base_change_real_or_cm O.core.gl O.op4.op3.c16 O.op4.op1.bcN O.op4.op1.dn3 v4
theorem c3b : TotallyRealAndCMFunctoriality.SolubleExtensionFieldCase := UnitaryConverseTheorem.SolubleBaseChangeInduction.c3b_all O.core.gl (ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general O.mb) (archB_of O.ab) O.op4.ac O.op4.op3.supercuspidalCorrespondenceExists_holds (finalT1 O.core)
  (CMBaseChange.ramanujan_almost_all_rank_le_five O.core) (CMBaseChange.t4F O.core O.tt2) O.op4.op1.t4i
end Open
theorem tensor (O : Open) : TensorProductLocalParameters.T2 ∧ SatakeTensorOverCMFields := ⟨O.op4.op1.T2, O.op4.op1.T1c⟩
theorem theoremC (O : Open) : TotallyRealAndCMFunctoriality.FunctorialityTheorems := O.op4.op3.thmC O.aiW O.bcW O.c3b
end TotallyRealFunctoriality
