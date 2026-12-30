import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.TranslateFactorisation
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.Different
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.Separation
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.Series
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.CosetRepresentatives
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Invariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part04
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.Nonzero

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.EisensteinSums

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cusp → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.St_sh → WhittakerRays.St_expand → GeneralLinearForms.LocalZetaFunction.ClassNonemptyWithParameters → GeneralLinearForms.LocalZetaFunction.SimpleVectorExists → GeneralLinearForms.LocalZetaFunction.ClassClosedUnderSpan → GeneralLinearForms.LocalZetaFunction.LevelSatakePreservedOffSet → GeneralLinearForms.LocalZetaFunction.WhittakerFactorsAtPlace → GeneralLinearForms.LocalZetaFunction.FactorizationUnderCharacterScaling → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GeneralLinearForms.LocalZetaFunction.St_mod → GeneralLinearForms.LocalZetaFunction.ModulusWithGivenComponent → GeneralLinearForms.LocalZetaFunction.LevelIffLocalLevel → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → GeneralLinearForms.LocalZetaFunction.CongruenceSubgroupConjugate → GeneralLinearForms.LocalZetaFunction.LocallyConstantOfHasLevel → GeneralLinearForms.LocalZetaFunction.St_aaC := by
  intro hbas hcusp h1 _ hsh _ hclneS hsmp hclsp hemk hfk1 hfkc hcmp hq1 _ _ _ _ _ _ _ hp ha _ _ hkcj _ k _ _ _ _ v c S f af hv hUn hPar
  have hb := hbas k
  have hc := hcmp k f.n
  have hbox := GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hbas
  have hsa := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.main hbas hbox
  have hdif := GeneralLinearForms.Proofs₂.AdelicFourierDifferent.main hq1 hbas hsa hp
  have hsep := GeneralLinearForms.Proofs₂.AdelicFourierSeparation.main hbas hsa hp hdif
  have hfour := GeneralLinearForms.Proofs₂.AdelicFourierSeries.main hbas hbox hsa hp hsep ha
  have hm : ReductionTheory.St_mat := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main
  have hrep := GeneralLinearForms.Proofs₂.UnfoldingCosetRepresentatives.main hm
  have h2 := GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂.main hp ha hm h1
  have h3 := GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.main hp ha hm h1 h2
  have h4 := GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart.main hp hfour hm hrep h1 h2 h3
  obtain ⟨φ, M, hCl, hMd, -, hLev, hSat⟩ := hclneS k f S af hPar
  have hLv : Lev {v} M φ := fun y g hy => hLev y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩
  obtain ⟨φ', hE, hne, hSmp⟩ := hsmp k v f φ M hCl hLv
  obtain ⟨hLev', hSat'⟩ := hemk k v f.n S M af φ φ' hv hLev hSat hE
  have hCl' := hclsp k f φ φ' {v} hCl hE.1 hne
  obtain ⟨hcf, -⟩ := hCl'
  have hinv : IsInvariantRationalUnipotentFromRow f.n φ' := fun γ g _ => hcf.inv γ g
  obtain ⟨w₁, κ₁, hF1⟩ := hfk1 k v f φ' M (hclsp k f φ φ' {v} hCl hE.1 hne) (hMd.2.1 v) hSmp
  obtain ⟨w, κ, hF⟩ := hfkc k v f.n c φ' w₁ κ₁ hUn.1 hcf.cont hinv hF1
  obtain ⟨C, hC⟩ := hcf.bdd
  have hW : co c 0 φ' ≠ 0 := (h4 k f.n c (BoundedContinuousFunction.ofNormedAddCommGroup φ' hcf.cont C hC) hUn.1 ((hcusp k f.n φ').1 hcf)).2
    (fun h => hne (by have := congrArg (fun F : AdelicBoundedContinuous k f.n => (F : G k f.n → ℂ)) h; exact this))
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hW
  obtain ⟨y, x, rfl, hy, hx⟩ := split hc S g0
  have h0 : ∀ u ∉ S, (0 : ℂ) ∉ af u := fun u hu => GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters.sat_ne hne (hSat' u hu)
  obtain ⟨Sh, -, -, -, hfac⟩ := hsh k f.n c S af (fun _ => 0) hUn (fun u hu => ⟨by simpa using (hSat' u hu).1, h0 u hu, by simp⟩)
  have hWy : co c 0 φ' y ≠ 0 := by
    intro h
    apply hg0
    rw [hfac 0 φ' hcf.cont hinv (fun u hu => by simpa [aZ] using hSat' u hu) y x hy hx, h, zero_mul]
    rfl
  refine ⟨fun h => φ' (h * y), fun x => w (x * gv v y), fun h => κ (h * y), ?_, local_factorisation_translate hc h1 v c φ' w κ y hF⟩
  refine ⟨⟨0, hcf.cont.comp (continuous_id.mul continuous_const), C, fun g => by simpa using hC (g * y)⟩, fun γ g _ => ?_, fun z => ?_, lev_tr hb hkcj S M hMd φ' hLev' y hy,
    fun u hu => ⟨sat_tr hc u y (hy u hu) φ' _ (hSat' u hu), h0 u hu⟩, ?_⟩
  · show φ' (rat γ * g * y) = φ' (g * y)
    rw [mul_assoc]; exact hcf.inv γ _
  · obtain ⟨e, he⟩ := hcf.cen z
    exact ⟨e, fun g => by show φ' (blockScalarDiagonal f.n z * g * y) = e * φ' (g * y); rw [mul_assoc]; exact he _⟩
  · rw [(h1 k f.n c).rt 0 φ' y 1, one_mul]
    exact hWy

end GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂
