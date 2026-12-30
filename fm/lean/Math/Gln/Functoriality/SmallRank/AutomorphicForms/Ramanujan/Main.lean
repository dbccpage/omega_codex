import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ExtremalShift
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.DescentFromLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.TensorPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.TwistParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.LiftExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.SquareIntegrableCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.CasselmanCriterion
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SolubleExtensions
import Gln.Functoriality.SmallRank.Statements.Ramanujan.AlgebraicFormsSoluble
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.Statements.Ramanujan.MatrixCoefficients
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
import Gln.Functoriality.SmallRank.Statements.IndependentRestatements.CuspFormsGLn
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.LargePowerSum
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ConverseFromLocalDominance
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.TwistDominance
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.PrincipalSeriesReduction
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FinitePlaceExponent
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.PoleAtOne
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.UOperatorEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.EntireOnLines
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.IrreducibleWhittakerModels
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.NoLocalPole
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.PrescribedUnitaryCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.MultisetPairingHall
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.PrescribedComplexComponent
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.HilbertSpaceCoefficient
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.LocalIntegralHolomorphy
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.PolynomialSections
import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GaugeIntegrability
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.AlgebraOfPairs
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.InductionForPairs
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.PolynomialBounds
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GodementSections
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ConvolvedKernels
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.Majorants
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GodementStepBounds
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.HeightsAndGauge
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.HolomorphicWhittakerFamilies
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.TotallyComplexExponents
section
open NumberField Filter
namespace CyclicBaseChange
open TotallyRealFunctoriality (ofUnitaryCusp)
namespace Top
theorem o3 : TotallyRealFunctoriality.FunctorialityHypotheses := (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).op4.op3
theorem o2 : TotallyRealFunctoriality.FunctorialityClauseHypotheses := o3.op2
theorem inn : AutomorphicTensorProduct.In := o2.core.gl
theorem hy : TotallyRealFunctoriality.TemperednessDescent.Hy := ⟨inn, o2.sch, TotallyRealFunctoriality.v4, o2.toOp1.bcN, o2.smF, TotallyRealFunctoriality.inf4 inn o2.mb, CMBaseChange.t4F o2.core o2.tt2, o2.t4i, RankinSelbergTheory.Main.ms⟩
theorem sh0 : ExtremalShiftBound := CyclicBaseChange.sh0 inn
theorem sym : Sym := CyclicBaseChange.symS inn
theorem sh : Sh := CyclicBaseChange.sh sh0 sym
theorem exE : ExE := CyclicBaseChange.exE inn
theorem delT : ExponentBelowHalfExists := CyclicBaseChange.delT inn
theorem pow : Pow := CyclicBaseChange.pow inn
theorem tGx : TGx := CyclicBaseChange.tGx LocalLanglandsCorrespondence.Top.tensor.1 LocalLanglandsCorrespondence.Top.tensor.2
theorem invF : FiniteExponentInvariance := CyclicBaseChange.invF o2.sch o2.t3F
theorem invI : InfiniteExponentInvariance := CyclicBaseChange.invI inn (CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement o2.mb)
theorem cls : Cls := CyclicBaseChange.cls inn sym sh delT pow
theorem t4S : T4S := CyclicBaseChange.t4S hy
theorem bdDn : BdDn := CyclicBaseChange.bdDn hy
theorem pInf : TemperedOfCongruentAtInfinity := CyclicBaseChange.pInf hy tGx cls invF invI t4S bdDn
theorem pFin : TemperedOfCongruentAtFinitePlace := CyclicBaseChange.pFin hy tGx cls invF invI t4S bdDn
theorem qAE : HalfCongruentBoundAE := CyclicBaseChange.qAE hy tGx cls invF invI t4S bdDn
end Top
theorem ramAlg : RamAlg := by
  rintro F _ _ h f ⟨τ, l, hl, c⟩
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := model F h
  obtain ⟨π, M⟩ := m f
  refine M.tmp (Top.pInf k tr π ⟨τ.comp (σ : k →+* F), fun a ha b hb => ?_⟩)
  have e : exI (τ.comp (σ : k →+* F)) (ofUnitaryCusp π) = l.map (·.re) := congrArg _ (M.inf τ l hl)
  rw [e] at ha hb
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
  simpa using c x hx y hy
theorem ramSq : RamSq := by
  rintro F _ _ h f ⟨v, hv⟩
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := model F h
  obtain ⟨π, M⟩ := m f
  exact M.tmp (Top.pFin k tr π ⟨pl v, jacS k π _ (M.jp _ v hv)⟩)
end CyclicBaseChange
end
section
open NumberField
namespace CyclicBaseChange
open SolvableCase
namespace SolvableCase
theorem O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh
theorem I : AutomorphicTensorProduct.In := O.core.gl
theorem hx : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general O.mb
theorem hB : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of O.ab
theorem hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete := O.op4.ac
theorem inf : UnitaryConverseTheorem.SolubleBaseChangeInduction.WeakBaseChangeInfinitesimalCharacter := UnitaryConverseTheorem.SolubleBaseChangeInduction.inf' I hx hB hC
theorem bs : CMFieldHalfIntegrality := cmFieldHalfIntegrality_of_tempered Top.pInf O.op4.op3.supercuspidalCorrespondenceExists_holds (TotallyRealFunctoriality.smf I) UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf
theorem core (F K L : CharactersWithLocalConditions.Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (h1 : F ≤ K) (h2 : K ≤ L)
    (st : CharactersWithLocalConditions.SolStep F L) (π : AutomorphicTensorProduct.CF K) (c : ℝ) (u : π.f.Unitary) (al : InfCharRealPartsCongruent c {π}) :
    UnitaryConverseTheorem.SolubleBaseChangeInduction.HalfIntegralInfinityType {π} ∧ ∀ w, UnitaryConverseTheorem.SolubleBaseChangeInduction.HalfIntegralSupportExponents {π} w :=
  corec bs UnitaryConverseTheorem.SolubleBaseChangeInduction.fieldX inf (UnitaryConverseTheorem.SolubleBaseChangeInduction.temperedCyclicDescent_of_temperedIffHalfIntegral (UnitaryConverseTheorem.SolubleBaseChangeInduction.up' I hx hB hC) inf UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf)
    (UnitaryConverseTheorem.SolubleBaseChangeInduction.temperedFromInduction_of_halfIntegral (CMBaseChange.ramanujan_almost_all_rank_le_five O.core) O.op4.op1.t4i UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf) (UnitaryConverseTheorem.SolubleBaseChangeInduction.ai' I hx hB hC) (UnitaryConverseTheorem.SolubleBaseChangeInduction.bc' I hx hB hC)
    UnitaryConverseTheorem.SolubleBaseChangeInduction.locEx F K L h1 h2 st π u al
end SolvableCase
theorem ramAlgSol : RamAlgSol := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _ _ hs f c hf
  obtain ⟨π, -, -, hi, -, ht⟩ := RamanujanSelberg.dnF K f
  obtain ⟨f₀, k, l, _, _, _, ⟨σ⟩, a, b, st⟩ := RamanujanSelberg.mod.2 F K L hs
  obtain ⟨pl, hq, hd, hu⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr σ
  obtain ⟨x, r⟩ := hd π
  refine ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r ((RamanujanSelberg.b3 RamanujanSelberg.parU RamanujanSelberg.jacB).1 k x (sol O.op4.op3.supercuspidalCorrespondenceExists_holds (TotallyRealFunctoriality.smf I) UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf
    (fun F K L _ _ _ h1 h2 st π c u al => core F K L h1 h2 st π c u al) f₀ k l a b st x c fun φ z hz => ?_)))
  have e : φ = (φ.comp (σ.symm : K →+* k)).comp (σ : k →+* K) := by
    ext y; simp
  rw [e] at hz
  have h2 := r.hinf (φ.comp (σ.symm : K →+* k))
  change z ∈ RamanujanSelberg.inf x _ at hz
  rw [h2] at hz
  obtain ⟨l', hl', hc⟩ := hf (φ.comp (σ.symm : K →+* k))
  rw [hi _ _ hl'] at hz
  exact hc z hz
end CyclicBaseChange
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
open TotallyRealFunctoriality (ofUnitaryCusp)
theorem tempered_of_temperedAE₃ : ForallTotallyRealOrCM fun F _ _ => ∀ f : RamanujanSelberg.Form F, f.IsTemperedAtAlmostAllPlaces → f.Tempered := by
  intro F _ _ h f hf
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := model F h
  obtain ⟨π, M⟩ := m f
  refine M.tmp (Top.t4S k tr π ?_)
  have e : ∀ᶠ v in cofinite, CMBaseChange.Tp {ofUnitaryCusp π} (pl v) := hf.mono fun v ⟨a, ha, hn⟩ => by
    obtain ⟨s, e⟩ := M.sat v a ha
    refine ⟨AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s, fun α hα => hn α ?_⟩
    rw [AutomorphicTensorProduct.isobaric_satake_singleton] at hα
    exact e ▸ hα
  have e2 := pl.symm.injective.tendsto_cofinite.eventually e
  exact e2.mono fun v h => by simpa using h
variable {F : Type} [Field F] [NumberField F]
theorem ConjugateCuspForm.infinite_finitePlace_type : Infinite (Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)
theorem same_n {f g : Form F} (h : CuspFormTheorems.Same f g) : f.n = g.n := by
  have : Infinite (Pl F) := ConjugateCuspForm.infinite_finitePlace_type
  obtain ⟨v, a, h1, h2⟩ := h.exists
  exact h1.1.symm.trans h2.1
theorem eig_of_same {f g : Form F} (h : CuspFormTheorems.Same f g) : IsHeckeEigenformAlmostEverywhere g.φ :=
  h.mono fun _ ⟨a, _, h2⟩ => ⟨a, h2⟩
theorem tempered_of_same_class (hF : IsTotallyReal F ∨ IsCMField F) {f g : Form F} (h : CuspFormTheorems.Same f g) (t : g.Tempered) :
    f.Tempered :=
  tempered_of_temperedAE₃ F hF f (h.mono fun v ⟨a, h1, h2⟩ => ⟨a, h1, t.2.2.2.1 v a h2⟩)
theorem restated_ramanujan_algebraic (h : RamAlg) : CuspFormTheorems.T1 := by
  intro F _ _ hF f _ ⟨x, hx⟩
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨l, ⟨g, hs, hi⟩, hl⟩ := hx τ
  refine tempered_of_same_class hF hs (h F hF g ⟨τ, l, hi, fun a ha b hb => ?_⟩)
  obtain ⟨m, hm⟩ := hl a ha
  obtain ⟨m', hm'⟩ := hl b hb
  refine ⟨m - m', ?_⟩
  have : a - b = ((m - m' : ℤ) : ℂ) := by push_cast; linear_combination hm - hm'
  rw [this]; simp
theorem cuspFormTheorem_of_ramanujanL2 (h : RamanujanTemperedOfSquareIntegrableCoefficient) : CuspFormTheorems.T2 := by
  intro F _ _ hF f _ ⟨v, g, hs, hq⟩
  exact tempered_of_same_class hF hs (h F hF g (eig_of_same hs) ⟨v, hq⟩)
theorem cuspFormTheorem_of_bound (h : Bound) : CuspFormTheorems.T3 := fun F _ _ hF f => h F hF f
theorem tempered_of_temperedAt_finite_place (h : TemperedOfTemperedAtOnePlace) : ∀ (F : Type) [Field F] [NumberField F], CuspFormTheorems.IsTotallyRealOrCM₃ F → ∀ f : Form F, CuspFormTheorems.Eig f →
    (∃ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) → f.Tempered := fun F _ _ hF f hE => h F hF f hE
theorem restated_primeIdeal (h : PrimeIdeal) : CuspFormTheorems.T7 := h
end CyclicBaseChange
end
end
section
end
section
open NumberField Filter
namespace CyclicBaseChange
open TotallyRealFunctoriality (ofUnitaryCusp)
theorem bd_of {F : Type} [Field F] [NumberField F] {k : CharactersWithLocalConditions.Fld} [NumberField k] {σ : k ≃+* F} {pl f} {π : AutomorphicRepresentationsGL.UC k}
    (M : FormModel σ pl f π) (u : Upg) (tr : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (hq : ∀ v, SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v) {δ : ℝ} (b : ExponentBoundAE {ofUnitaryCusp π} δ) :
    ∀ v a, RamanujanSelberg.Sat v f.φ a → ∀ z ∈ a, ‖z‖ ≤ RamanujanSelberg.q v ^ δ := fun v a h z hz => by
  obtain ⟨s, e⟩ := M.sat v a h
  rw [← hq]
  exact u k tr (ofUnitaryCusp π) δ π.2.2 b (pl v) (CMBaseChange.spherical_singleton_iff.2 s) z (by rw [CMBaseChange.satake_singleton₃]; exact e ▸ hz)
theorem bound_of (u : Upg) : Bound := by
  rintro F _ _ h f h2
  obtain ⟨k, _, σ, pl, tr, -, hq, m⟩ := model F h
  obtain ⟨π, M⟩ := m f
  obtain ⟨c, hc, -⟩ := Top.tGx k tr
  have e : (ofUnitaryCusp π).rk = f.n := M.rk
  exact bd_of M u tr hq (e ▸ ramanujanBoundAE_of_inputs Top.inn Top.delT Top.exE k c hc (ofUnitaryCusp π) π.2.2 (e ▸ h2))
theorem quarter_of (u : Upg) : Quarter := by
  rintro F _ _ h f c
  obtain ⟨k, _, σ, pl, tr, -, hq, m⟩ := model F h
  obtain ⟨π, M⟩ := m f
  refine bd_of M u tr hq (Top.qAE k tr (ofUnitaryCusp π) π.2.2 (c.imp (fun ⟨v, hv⟩ => ⟨pl v, (jacT k π _ (M.jp _ v hv)).2⟩)
    fun ⟨τ, l, hl, c⟩ => ⟨τ.comp (σ : k →+* F), fun a ha b hb => ?_⟩))
  have e : exI (τ.comp (σ : k →+* F)) (ofUnitaryCusp π) = l.map (·.re) := congrArg _ (M.inf τ l hl)
  rw [e] at ha hb
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨m, hm⟩ := c x hx
  obtain ⟨m', hm'⟩ := c y hy
  exact ⟨m - m', by push_cast; linarith⟩
theorem oneFin_of (o : TemperedOfTemperedAtFinitePlace) : OneFin := by
  rintro F _ _ h f ⟨v, hv⟩
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := model F h
  obtain ⟨π, M⟩ := m f
  exact M.tmp (o k tr π ⟨pl v, (jacT k π _ (M.jp _ v hv)).1⟩)
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem nonunitaryTensorDominance_holds : NonunitaryTensorAtSplitPrincipalSeries := CyclicBaseChange.nonunitaryTensorDominance_of_tensorDominance o2.core (CMBaseChange.w2I o2.core o2.tt2)
  (tensorProductWithDominance_holds inn CMBaseChange.comb (CMBaseChange.ex2 inn) (CMBaseChange.local_LFactor_poles inn) (converse_with_dominance_of_localDominance locDom))
theorem exponentDictionary_holds : ExponentDictionary := CyclicBaseChange.exponentDictionary_of_supercuspidal inn o2.sch
theorem upX : UpX := CyclicBaseChange.upX o2.sch o3.recT o2.smF o2.recS o3.X2'
theorem redP : PrincipalSeriesReduction := CyclicBaseChange.principalSeriesReduction_holds o2.core hy (CMBaseChange.principalSeriesOverTower_of_core o2.core (AutomorphicTensorProduct.own o2.core))
theorem topC : FinitePlaceExponentLeOfAE := CyclicBaseChange.finitePlaceExponentLeOfAE_holds inn redP upX exponentDictionary_holds (splitPlaceExponentBound_holds inn (AutomorphicTensorProduct.finalT1 o2.core) sh nonunitaryTensorDominance_holds)
theorem upgradeStatement_holds : Upg := CyclicBaseChange.finitePlace_exponent_bound_of_ae inn exponentDictionary_holds topC
end Top
theorem bound : Bound := bound_of Top.upgradeStatement_holds
theorem quarter : Quarter := quarter_of Top.upgradeStatement_holds
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem noT1 : NoQuarterExponents := CyclicBaseChange.noQuarterExponents_holds redP upX (noTypeOneFinitePlace_of_tensorDominance inn (AutomorphicTensorProduct.finalT1 o2.core) sym sh delT invF exponentDictionary_holds nonunitaryTensorDominance_holds)
theorem oneF : TemperedOfTemperedAtFinitePlace := CyclicBaseChange.oneF inn tGx sym sh delT pow invF noT1 t4S
end Top
theorem oneFin : OneFin := oneFin_of Top.oneF
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem ramanujanTemperedOfSquareIntegrableCoefficient_holds : RamanujanTemperedOfSquareIntegrableCoefficient := ramanujanTemperedOfSquareIntegrableCoefficient_of_finite Top.pFin
theorem temperedOfTemperedAtOnePlace_holds : TemperedOfTemperedAtOnePlace := temperedOfTemperedAtOnePlace_of_finite Top.oneF
theorem boundU' : HeckeUEigenvalueBound := boundU Top.inn Top.tGx (ramanujanBoundAE_of_inputs Top.inn Top.delT Top.exE) Top.exponentDictionary_holds Top.topC
theorem ramAll : RamAlg ∧ RamSq ∧ Bound ∧ Quarter ∧ OneFin ∧ RamanujanTemperedOfSquareIntegrableCoefficient ∧ TemperedOfTemperedAtOnePlace ∧ HeckeUEigenvalueBound :=
  ⟨ramAlg, ramSq, bound, quarter, oneFin, ramanujanTemperedOfSquareIntegrableCoefficient_holds, temperedOfTemperedAtOnePlace_holds, boundU'⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem mb : TensorProductLocalParameters.StrongMultiplicityOnePair := CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement o2.mb
theorem twist_tempered : TwistsTempered := CyclicBaseChange.twist_tempered_of_infinite_places pInf
theorem nonvanishingUnramifiedCM_holds : NonvanishingUnramifiedCM := nonvanishingUnramifiedCM_of_order (nonvanishingUnramifiedCMOrder_of_lift entire_on_every_line (tLift3 pInf o2.sch o2.smF)) (genD inn)
theorem nVX : NonvanishingEvenCM := CyclicBaseChange.nVX inn AutomorphicTensorProduct.fl nonvanishingUnramifiedCM_holds (chiT (SolubleTowers.extC SolubleTowers.extA))
theorem sumI : ComplexExponentsAdd := CyclicBaseChange.complexExponentsAdd_of_split o2.core ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (complexExponentsAddSplit_holds o2.core sym sh delT
  (zeroX2 o2.core (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds inn) RankinSelbergTheory.PoleAnalysis.poleG2 mb twist_tempered o2.sch o2.t3F o2.smF) (zeroMirrorImage_of_inputs inn mb twist_tempered o2.smF o2.sch) nVX)
theorem topI : InfinitePlaceExponentBound := CyclicBaseChange.topI inn (AutomorphicTensorProduct.finalT1 o2.core) sh sumI
end Top
theorem boundInf' : BoundInf := boundInf Top.hy model Top.tGx (ramanujanBoundAE_of_inputs Top.inn Top.delT Top.exE) Top.topI
theorem boundInf2' : InfinitePlaceBoundTowardRamanujan := boundInf2 Top.hy model Top.tGx (ramanujanBoundAE_of_inputs Top.inn Top.delT Top.exE) Top.topI
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem dominance_at_infinity_of_finite_part_vanishing (tz : FinitePartVanishesToPoleOrder) : MultiplicityDominanceAtPlace := CyclicBaseChange.dominance_at_infinity_of_density o2.core ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (dominance_at_infinity_zero_of_nonvanishing o2.core
  (zero_order_of_finite_part_vanishing o2.core (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds inn) tz twist_tempered o2.sch o2.t3F o2.smF) (zeroMirrorImageOrder_of_inputs inn mb twist_tempered o2.smF o2.sch) nVX)
theorem oneI (tz : FinitePartVanishesToPoleOrder) : TemperedOfHalfIntegralAtInfinity := CyclicBaseChange.oneI hy inn (AutomorphicTensorProduct.finalT1 o2.core) sym sh delT pow invI
  (noTypeOneComplexPlace_of_inputs inn (AutomorphicTensorProduct.finalT1 o2.core) sym sh delT cls invI topI (dominance_at_infinity_of_finite_part_vanishing tz))
end Top
theorem oneInf_of (tz : FinitePartVanishesToPoleOrder) : OneInf := oneInf model (Top.oneI tz)
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem V.l2_converse_at_infinity : V.ArchimedeanTemperedConverse := V.archimedeanTemperedConverse_holds (fun 𝕜 _ => ⟨V.smallLowerBlockVolume_holds 𝕜, V.hold 𝕜, V.kFiniteCoefficientDecay_holds 𝕜, V.langlandsLimitAgainstDecay_holds 𝕜, V.zer 𝕜⟩) V.hilEx V.invariantProbMeasureUnique_holds V.mem
theorem cuspFormTheorem_four : CuspFormTheorems.T4 := V.cuspFormT4_of_convI_quarter_oneL2 V.l2_converse_at_infinity quarter temperedOfTemperedAtOnePlace_holds
end CyclicBaseChange
end
section
namespace CyclicBaseChange.I
theorem hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula := by open ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections in exact iwasawaMeasureFormula_holds
theorem auxiliaryRamanujanStatement_holds : PGF := pGF hI
theorem sb : SB := sB hI auxiliaryRamanujanStatement_holds (gS hI)
theorem sp : Span := span hI auxiliaryRamanujanStatement_holds pGD compactPolynomialStatement_holds (gS hI) sb
theorem g2 : GT2 := gT2 hI
section
variable (p : PI)
include p
theorem irr' : Irr := irr hI compactPolynomialStatement_holds sb g2 p (van hI g2) sp
theorem gj1 : GJ1 := gJ1 hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds sb g2 p sp (irr' p) (tate hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds)
theorem loc' : Loc := loc auxiliaryRamanujanStatement_holds sb (gj1 p) (gJ2 hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds sb g2 p sp (irr' p) (tate hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds) (gj1 p) (ana compactPolynomialStatement_holds)) (recT hI) hI
theorem finite_part_vanishes_to_pole_order_of_link (d : PadL) (l : WhittakerSumOfKFiniteProducts) : FinitePartVanishesToPoleOrder :=
  trueZ_of hI auxiliaryRamanujanStatement_holds sb (loc' p) d (tC hI) (link facOp sb (irr' p) l) (globI hI g2)
end
end CyclicBaseChange.I
end
section
namespace CyclicBaseChange.I
theorem pi' : PI := pI hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds sb
theorem irrAll : Irr := irr' pi'
theorem locAll : Loc := loc' pi'
theorem link1' : WhittakerSumOfKFiniteProducts := link1 hI ArchimedeanWhittakerTheory.Ker.kerT coefB facOp compactPolynomialStatement_holds sb g2 pi' sp irrAll
theorem linkAll : Link := link facOp sb irrAll link1'
end CyclicBaseChange.I
end
section
namespace CyclicBaseChange
theorem finite_part_vanishes_to_pole_order : FinitePartVanishesToPoleOrder := I.finite_part_vanishes_to_pole_order_of_link I.pi' (I.padL I.hI) I.link1'
theorem oneInfAll : OneInf := oneInf_of finite_part_vanishes_to_pole_order
end CyclicBaseChange
end
section
namespace CyclicBaseChange.I
theorem tz (k : CharactersWithLocalConditions.Fld) [NumberField k] [NumberField.IsTotallyComplex k] : CyclicBaseChange.C.CriticalStripHolomorphy k :=
  totallyComplex_exponent_statement_of_bounds hI auxiliaryRamanujanStatement_holds sb locAll (padG hI) (holomorphy_in_exponents hI) har tCG linkAll (globR hI g2) k
end CyclicBaseChange.I
end
