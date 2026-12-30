import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part22
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part26
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.PotentiallyGoodEpsilonExponent
open TotallyRealModularity.RootsOfUnityModPrime TotallyRealModularity.InertiaTwelfthRoot TotallyRealModularity.LocalReciprocityTwist TotallyRealModularity.TameConductorBound TotallyRealModularity.TameEpsilonFactor
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledExponentAuxiliary.exp_of (h : TotallyRealModularity.TateModuleLocalGlobalCompatibility) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower)
    (tx : EllipticTateModule.T.TateModuleExistence) (tg : EllipticTateModule.T.TateModuleGoodReduction) (br : EllipticTateModule.T.MinimalModelComparison) (I2 : EpsilonIrreducibleRankTwo) : TotallyRealModularity.EpsilonExponentPotGood := by
  intro k _ _ W _ π hm v hj ha h6
  obtain ⟨hw, -, hM⟩ := hm
  set x := ptV k v with hx
  have hP := x.max
  have hv : x.P.under (NumberField.RingOfIntegers k) = v.asIdeal := x.ov
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have Bk := TotallyRealModularity.ConstantTraceCosets.goodAt_compare_good br W hW0 hP v hv
  have hJ := TotallyRealModularity.ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj hv
  have ng : ¬ Good W v := ha.not_hasGoodReduction
  obtain ⟨N, fN, gN, hN⟩ := TotallyRealModularity.potentiallyGoodReduction_holds k _ _ Bk.1 hP hJ
  obtain ⟨φ0, hφ0⟩ := exists_frob k x.P
  have a1 : ∀ y : Zb, φ0 • y - y ^ (GaloisComparison.qq k x.P ^ 1) ∈ x.P := fun y => by rw [pow_one]; exact hφ0.2 y
  obtain ⟨-, -, -, z0, d2, -⟩ := (BundledImplications.L.BundledModularity.BundledBaseChangeLemmas.generalLinearAtP₂ hGA1) mf C sm br tx tg pu fa W π hw hM v N fN gN hN hφ0.1 a1 one_pos
  have hcore := (BundledImplications.L.BundledModularity.BundledBaseChangeLemmas.core hGA1) mf C sm pu fa TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds tx tg br W π hw hM v hj ng
  obtain ⟨N', i12, icomm, two⟩ := par_two h S tx tg br W π hw hM v hj h6
  have h12 : ((12 : ℕ) : NumberField.RingOfIntegers k) ∉ v.asIdeal := fun hm => h6 (by
    have e : ((12 : ℕ) : NumberField.RingOfIntegers k) = 2 * (2 * 3) := by norm_num
    rw [e] at hm
    have e6 : (6 : NumberField.RingOfIntegers k) = 2 * 3 := by norm_num
    rw [e6]
    rcases v.isPrime.mem_or_mem hm with h2 | h2
    · exact v.asIdeal.mul_mem_right _ h2
    · rcases v.isPrime.mem_or_mem h2 with h3 | h3
      · exact v.asIdeal.mul_mem_right _ h3
      · exact v.asIdeal.mul_mem_left _ h3)
  have t : Valued.v ((12 : ℕ) : x.K) = 1 := nat_v h12
  have h12P : ((12 : ℕ) : Zb) ∉ x.P := fun hm => h12 (by
    rw [← hv]; exact Ideal.mem_comap.2 (by rw [map_natCast]; exact hm))
  have comm : ∀ σ ∈ LocalInertiaGroup x.k x.P, ∀ τ ∈ LocalInertiaGroup x.k x.P, σ⁻¹ * τ⁻¹ * σ * τ ∈ LocalInertiaGroup x.k x.P := fun σ hσ τ hτ =>
    mul_mem (mul_mem (mul_mem (inv_mem hσ) (inv_mem hτ)) hσ) hτ
  show ∃ c : ℂ, ∀ s, epsPsi x (psi x) (AutomorphicRepresentationsGL.Cusp.par x π) s =
    c * (x.q : ℂ) ^ (-((((2 + 2 * (nP v : ℝ)) : ℝ) : ℂ) * s))
  have mcast : ((((2 + 2 * (nP v : ℝ)) : ℝ) : ℂ)) = (((2 + 2 * nPsi x (psi x) : ℤ) : ℂ)) := by
    push_cast; rfl
  rw [mcast]
  rcases shape z0 d2 with ⟨e, hφ, he2⟩ | ⟨e₁, e₂, hφ, h₁, h₂⟩
  · obtain ⟨⟨a, j⟩, r⟩ := e
    have j0 : j = 0 := z0 _ (by rw [hφ]; exact Multiset.mem_singleton_self _)
    subst j0
    obtain ⟨n, ρ, sm', ir, bd, ea, an, -⟩ := irr_dim a
    have n2 : n = 2 := by
      have : (n : ℂ) = 2 := an.symm.trans he2
      exact_mod_cast this
    subst n2
    let S : Set G := {g | g ∈ LocalInertiaGroup x.k x.P ∧ g ∈ Gal N'}
    have hS : ∀ g : x.W, (g : G) ∈ S → ρ g = 1 := fun g hg => eq_one_of_trace_eq_two₂ bd (by
      have := two g hg.1 hg.2
      rw [chP_apply_inertia _ hg.1, hφ] at this
      simp only [Multiset.map_singleton, Multiset.sum_singleton, Nat.cast_zero, zero_add, mul_one] at this
      rw [ea, ch, subgroupExtendByZero_of_mem₂ _ g.2] at this
      exact this)
    obtain ⟨c, hc2⟩ := I2 x ρ S sm' ir bd h12P hS (fun σ hσ => ⟨pow_mem hσ 12, i12 σ hσ⟩)
      (fun σ hσ τ hτ => ⟨comm σ hσ τ hτ, icomm σ hσ τ hτ⟩)
    refine ⟨c * (x.q : ℂ) ^ (-((((2 + 2 * nPsi x (psi x) : ℤ) : ℂ)) * r)), fun s => ?_⟩
    rw [hφ]
    show (Multiset.map _ _).prod = _
    rw [Multiset.map_singleton, Multiset.prod_singleton]
    show indecomposableEpsilon x (psi x) (a, 0) (s + r) = _
    rw [epsI_zero_eq_eps0, ea, hc2, q_pow]
  · obtain ⟨⟨a₁, j₁⟩, r₁⟩ := e₁
    obtain ⟨⟨a₂, j₂⟩, r₂⟩ := e₂
    have j1 : j₁ = 0 := z0 ((a₁, j₁), r₁) (by rw [hφ]; simp)
    have j2 : j₂ = 0 := z0 ((a₂, j₂), r₂) (by rw [hφ]; simp)
    subst j1 j2
    have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
    obtain ⟨ab₁, mu₁⟩ := one_dim a₁ h₁
    obtain ⟨ab₂, mu₂⟩ := one_dim a₂ h₂
    have val : ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N' → a₁.1 g = 1 ∧ a₂.1 g = 1 := fun g gI gN => by
      have := two g gI gN
      rw [chP_apply_inertia _ gI, hφ] at this
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, Nat.cast_zero, zero_add, mul_one] at this
      have gW := (W.le x).1 gI
      exact ⟨two_one (ab₁ g gW) (ab₂ g gW) this, two_one (ab₂ g gW) (ab₁ g gW) (by rw [add_comm]; exact this)⟩
    have p12 : ∀ σ ∈ LocalInertiaGroup x.k x.P, a₁.1 σ ^ 12 = 1 ∧ a₂.1 σ ^ 12 = 1 := fun σ hσ => by
      have v := val _ (pow_mem hσ 12) (i12 σ hσ)
      have σW := (W.le x).1 hσ
      rw [mu₁ σ σW, mu₂ σ σW] at v
      exact v
    have g := (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2
    obtain ⟨c₁, hc₁⟩ := epsilon_tame_character a₁ h₁ (hcore ((a₁, 0), r₁) (by rw [hφ]; simp)) (fun σ hσ => (p12 σ hσ).1) t g
    obtain ⟨c₂, hc₂⟩ := epsilon_tame_character a₂ h₂ (hcore ((a₂, 0), r₂) (by rw [hφ]; simp)) (fun σ hσ => (p12 σ hσ).2) t g
    refine ⟨c₁ * (x.q : ℂ) ^ (-((((1 + nPsi x (psi x) : ℤ) : ℂ)) * r₁)) *
      (c₂ * (x.q : ℂ) ^ (-((((1 + nPsi x (psi x) : ℤ) : ℂ)) * r₂))), fun s => ?_⟩
    rw [hφ]
    show (Multiset.map _ _).prod = _
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    show indecomposableEpsilon x (psi x) (a₁, 0) (s + r₁) * indecomposableEpsilon x (psi x) (a₂, 0) (s + r₂) = _
    rw [epsI_zero_eq_eps0, epsI_zero_eq_eps0, hc₁, hc₂, q_pow, q_pow x c₂]
    rw [show (((2 + 2 * nPsi x (psi x) : ℤ) : ℂ)) = ((1 + nPsi x (psi x) : ℤ) : ℂ) + ((1 + nPsi x (psi x) : ℤ) : ℂ)
      by push_cast; ring, add_mul, neg_add, Complex.cpow_add _ _ (q_ne x)]
    ring
end TotallyRealModularity.PotentiallyGoodEpsilonExponent
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex IsDedekindDomain
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
open WeilDeligneTheory (ptV)
noncomputable section
namespace ModularityOverCMFields
namespace PairFunctionalEquation₂
open TotallyRealModularity TotallyRealModularity.ConstantTraceCosets
variable {k : Fld} [NumberField k]
end PairFunctionalEquation₂
open TotallyRealModularity PairFunctionalEquation₂ SphericalUnramifiedParameter
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.conductor_away_two_three_cm_field (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) (mf : IsobaricModularityOverCMFields) (loz : Zz.LocalFactorIntegralJBad)
    (lom : Zz.LocMc) (na : Zz.NotAbZ) (ze : Zz.ZEm) (bc : BigImageTrichotomyCM) (mz : TotallyRealModularity.TateModuleNonIntegralJ) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (pg : TotallyRealModularity.PotentiallyGoodReduction)
    (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : FunctionalEquationWithConductor₂ :=
  functionalEquationWithConductor_of_local_exponents pu mf (BundledImplications.L.BundledPotentialModularity.epsC hGA1) loz lom (expUc pu S (TotallyRealFunctoriality.smf I) (ModularityOverCMFields.Z.localParameterDetOne_of S) bc mz na ze)
    (expPMc S (TotallyRealFunctoriality.smf I) (ModularityOverCMFields.Z.localParameterDetOne_of S) bc mz na ze) (expPGc mf I S T X2 fa pg no)
end ModularityOverCMFields
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
include hGA1 hCoh in
open Z Zz in
theorem _root_.BundledImplications.L.BundledPotentialModularity.second_bundled_conditional_consequence (g : LGp) : ZEm :=
  have S := (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds
  have hA : LocalParameterDetOne₂ := localParameterDetOne_of S
  have hB : InertiaTrivialSphericalOrSteinberg := inertiaTrivialSphericalOrSteinberg_of S (BundledImplications.K.main_theorem_of_hypothesis hGA1) psU
  eigenvalues_nonintegral_j (kummer_reduction kg (kHOf_holds kg ki) kummerTwoPowerRootMoved_holds ra rb rc chb) chb iota TotallyRealModularity.oddOrderPrimesChebotarev_holds (unitaryGenericParameterEigenvalue_of S (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.op2.smF)
    (zCmOf_holds g TotallyRealModularity.gm imIrr hA hB (fldZOf hCoh TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds genericTorsionForLargePrimes_holds imOf)
      (baseChangeCMReduction_of_In (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) ModularityAssembly.cusp TotallyRealModularity.cc (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1) hA hB))
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.finalL (h : ModularityLiftingOnePlaceBound) (g : LGp) : EllipticLocalGlobalCompatibility :=
  localGlobalCompatibilityOfInputs_holds₃ (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' ((BundledImplications.L.BundledPotentialModularity.modF hGA1 hCoh) h g) bigImageTrichotomyCM_holds TotallyRealModularity.mulZ (Zz.notAbZ (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1)) ((BundledImplications.L.BundledPotentialModularity.second_bundled_conditional_consequence hGA1 hCoh) g)
    TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds TotallyRealModularity.potentiallyGoodReduction_holds
include hGA1 hCoh in
open Z Zz in
theorem _root_.BundledImplications.L.BundledPotentialModularity.finalC (h : ModularityLiftingOnePlaceBound) (g : LGp) : FunctionalEquationWithConductor₂ :=
  have S := (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds
  (BundledImplications.L.BundledPotentialModularity.conductor_away_two_three_cm_field hGA1) (BundledImplications.K.BundledLowRankResults.parU hGA1) S (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' ((BundledImplications.L.BundledPotentialModularity.modF hGA1 hCoh) h g)
    (locZcOf (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl S (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' ((BundledImplications.L.BundledPotentialModularity.modF hGA1 hCoh) h g) TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds)
    (locMcOf ((BundledImplications.L.BundledPotentialModularity.modF hGA1 hCoh) h g) bigImageTrichotomyCM_holds TotallyRealModularity.mulZ (notAbZ (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1)) ((BundledImplications.L.BundledPotentialModularity.second_bundled_conditional_consequence hGA1 hCoh) g) (finMOf S (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.op2.smF (localParameterDetOne_of S) TotallyRealModularity.mulZ))
    (notAbZ (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1)) ((BundledImplications.L.BundledPotentialModularity.second_bundled_conditional_consequence hGA1 hCoh) g) bigImageTrichotomyCM_holds TotallyRealModularity.mulZ TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.chr_holds : Chr := chr_of (BundledImplications.L.BundledGaloisRepImplications.Top.in1 hGA1 htwistedSpectral) (BundledImplications.L.BundledGaloisRepImplications.Top.up hGA1 htwistedSpectral)
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.exTwo_holds : ExTwo :=
  gTwoEx_holds UnitaryBaseChange.aut eulerPoincareProperties_holds SimpleTraceFormula.cuspidalModelComparison_holds UnitaryBaseChange.arc (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).smo (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.inTwo_of (h : ArchimedeanCentralAction.ArchCoch) : InTwo :=
  ⟨deRhamInputs_holds₂, deRhamIsomorphism_holds₂, poincareLemmaSymmetricSpace_holds, res_holds, retractAcyclic_holds, injC_holds, (BundledImplications.L.BundledAuxiliaryImplications.exTwo_holds hGA1), cmp_holds, cusp2_holds, avg2_holds, temperedL2EigenfunctionIsCuspidal_holds,
    eis2_holds, rng2_holds, weightStatementGL2_holds, arch2_of_harmonic_cochain h, nonEisensteinHarmonicEigenvector_of_ph CodifferentialOrthogonal.invariant_bump_statement_holds, TwistedTraceFormula.C.deg1, TwistedTraceFormula.C.deg2, UnitaryTraceFormula.localInputs, UnitaryTraceFormula.hL0, UnitaryTraceFormula.localTraceProperties_holds,
    UnitaryBaseChange.fla⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.a2o_of (h : ArchimedeanCentralAction.ArchCoch) : DerivedPatching.A2o := classToCuspFormTransfer_holds (a2outOf_holds ((BundledImplications.L.BundledAuxiliaryImplications.inTwo_of hGA1) h)) UnitaryTraceFormula.galoisAlgebraicCharacter_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.a2i_of (h : ArchimedeanCentralAction.ArchCoch) : DerivedPatching.A2i := parabolicStepImplication_holds₃ (cuspFormToClassOfInputs_holds₂ ((BundledImplications.L.BundledAuxiliaryImplications.inTwo_of hGA1) h)) UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.a2i_holds : DerivedPatching.A2i := (BundledImplications.L.BundledAuxiliaryImplications.a2i_of hGA1) archCoch_holds
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.a2o_holds : DerivedPatching.A2o := (BundledImplications.L.BundledAuxiliaryImplications.a2o_of hGA1) archCoch_holds
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
include hGA1 in
theorem _root_.BundledImplications.L.BundledLocalGlobalAtP.potentialModularity_lift_of_degreeShifting (hH : ArithmeticGroupCohomology.Top.TopFinH) (hm : LocalGlobalTorsion.Main2) (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.ModularityLiftingOnePlaceBound :=
  lift1Top hH ArithmeticGroupCohomology.geoP ArithmeticGroupCohomology.neatLevelPGL₂ ArithmeticGroupCohomology.dCfinP (BundledImplications.L.BundledAuxiliaryImplications.a2i_holds hGA1) (BundledImplications.L.BundledAuxiliaryImplications.a2o_holds hGA1) (LocalGlobalTorsion.T.th2_of_main2_of_degreeShiftingUniform hm hd (ModularityOverCMFields.resOf ModularityOverCMFields.imIrr))
include hGA1 in
theorem _root_.BundledImplications.L.BundledLocalGlobalAtP.localGlobal_at_p_of_topFinite (hH : ArithmeticGroupCohomology.Top.TopFinH) (hl : LocalGlobalTorsion.DistinctConjugateCharacters) (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.LGp :=
  local_global_at_p_of_galois hH ArithmeticGroupCohomology.geoP ArithmeticGroupCohomology.neatLevelPGL₂ ArithmeticGroupCohomology.dCfinP (BundledImplications.L.BundledAuxiliaryImplications.a2i_holds hGA1)
    (LocalGlobalTorsion.T.th2p_of_pglTwoSystemExists hl hd (ModularityOverCMFields.resOf ModularityOverCMFields.imIrr) pglTwo_system_exists B.congruent_characters_cohomology B.uOperator_invertible B.cohomology_base_change)
end DerivedPatching
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
include hGA1 in
theorem _root_.BundledImplications.L.BundledLocalGlobalAtP.lift1U (h2 : U.WeightZeroLiftingTheorem) : ModularityOverCMFields.Lift1U :=
  U.A.lift1M pglTwo_system_exists (BundledImplications.L.BundledAuxiliaryImplications.a2i_holds hGA1) (BundledImplications.L.BundledAuxiliaryImplications.a2o_holds hGA1) h2 (U.B.occurrenceTorsionToComplex_of_hypotheses U.a1f U.a1b B.complexProFree_holds B.cohomology_base_change) (U.B.eigensystem_of_pglTwoSystemExists U.a1b pglTwo_system_exists)
    (U.A.setup_exists G.discreteLog_character_exists) U.A.core
include hGA1 in
theorem _root_.BundledImplications.L.BundledLocalGlobalAtP.lift0U (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (h2 : U.WeightZeroLiftingTheorem) : ModularityOverCMFields.Lift0U :=
  U.A.lift0M pglTwo_system_exists (BundledImplications.L.BundledAuxiliaryImplications.a2i_holds hGA1) ho h2 (U.B.occurrenceTorsionToComplex_of_hypotheses U.a1f U.a1b B.complexProFree_holds B.cohomology_base_change) (U.B.eigensystem_of_pglTwoSystemExists U.a1b pglTwo_system_exists)
    (U.A.setup_exists G.discreteLog_character_exists) U.A.core
end DerivedPatching
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ArithmeticGroupCohomology
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.VH.siegelMiddleDegreeResidue_of_vanishing₃ (hV : MiddleDegreeVanishing.Van) (hB : TopBd) (hF : TopFin) (hH : Top.TopFinH) : SiegelMiddleDegreeResidue :=
  midU2_top BaseChangeAndInduction.Main.glob hV (BundledImplications.L.BundledAuxiliaryImplications.chr_holds hGA1 htwistedSpectral) hB hF (LocallySymmetricDeRham.s6abs_of diesLift) (UniformisedCompactification.GroupCohomologyBaseChange.baseChU hH geoU UniformisedCompactification.UniversalCoefficientTorsion.universalCoefficientsDvr_holds levDesc)
end ArithmeticGroupCohomology
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ArithmeticGroupCohomology
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.VH.midU2_of_van (hV : MiddleDegreeVanishing.Van) : SiegelMiddleDegreeResidue := (BundledImplications.L.VH.siegelMiddleDegreeResidue_of_vanishing₃ hGA1 htwistedSpectral) hV topBd topFin Top.topFinH
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.VH.degreeShiftingUniform_of_vanishing_bundled (hV : MiddleDegreeVanishing.Van) : LocalGlobalTorsion.DegreeShiftingUniform :=
  degreeShifting_of_chebotarev_topFin (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) topFin (LocallySymmetricDeRham.pieceEx_of runEx2_holds ((BundledImplications.L.VH.midU2_of_van hGA1 htwistedSpectral) hV) localHeckeRingExists_holds lrgSplit residueMap_holds) psiEx2
end ArithmeticGroupCohomology
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.bcL' : L.BcL :=
  L.bcL (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.modularityLiftingOverBase_of_lift₂ (b : Prop) (h : SplitLiftingStep b) : ModularityLiftingOverBase b := modularity_lifting_cm_reduction b h (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.fldL L.genOf (BundledImplications.L.BundledPotentialModularity.U.bcL' hGA1) (Z.localParameterDetOne_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) L.decomposedGenericPrimeAvoidsFinite_holds
  ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.potentialModularity_galoisCMField_of hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.bundled_conditional_consequence hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)) imIrr
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.desc : DescentCompositeIrreducible := descent_of_sphericalBaseChangeExactCM ⟨(BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl, (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds TotallyRealModularity.chebotarevDegreeOne_holds SolubleTowers.PrescribedCharacters.art
  ModularityAssembly.cusp (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledModularity.adj hGA1) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl) TotallyRealModularity.trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)
  (Z.localParameterDetOne_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) (Z.inertiaTrivialSphericalOrSteinberg_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) Z.psU)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.cgK (h : CgAllD) : CgK := cgKOf h
  (bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)) L.fldL L.genOf L.decomposedGenericPrimeAvoidsFinite_holds
  (resOf imIrr) (Z.localParameterDetOne_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.potentialModularity_of_potentialModularity (b : Prop) (h : PotentialModularityCM b) : PotentialModularityGaloisDisjoint b :=
  potentialModularityImplication_of_hyp ⟨(BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl, (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ b h ModularityAssembly.cusp (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
end ModularityOverCMFields.U
end
