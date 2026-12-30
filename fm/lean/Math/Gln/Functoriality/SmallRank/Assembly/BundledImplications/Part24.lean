import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part22
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part23
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GodementJacquetRankOne
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity
open AutomorphicTensorProduct (Isob cf satI)
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.exists_lFunction_eulerProduct [Fact CharCusp] (χ : Cusp k (Fin 1)) (hu : χ.Unitary) (hD : ∀ t, ¬ RankinSelbergTheory.Du χ (Hecke.one k).cusp t) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) χ) s)⁻¹) (F s)) ∧
      ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ) s) →
        RankinSelbergTheory.HasEulerProductFarRight P 1 F := by
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, -, -⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.jf1 hGA1) χ
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 1 1 χ (Hecke.one k).cusp P Pd ε one_pos one_pos hu u' J).1 hD
  refine ⟨F, dF, fun s hs => (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.hasProd_parameterLFactorInv_inv hGA1) χ hu hD P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 1 1 χ (Hecke.one k).cusp P Pd ε one_pos one_pos hu u' J v s hs) dF lF s hs, fun P' hP' => ?_⟩
  obtain ⟨x, h⟩ := lF
  exact ⟨x, fun s hs => by simpa only [hP, hP'] using h s hs⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.character_functional_equation_gamma [Fact CharCusp] [IsCMField k] (χ χ' : Cusp k (Fin 1)) (hu : χ.Unitary) (hd : χ' = χ.dual) {F F' : ℂ → ℂ}
    (dF : Differentiable ℂ F) (dF' : Differentiable ℂ F')
    (lF : ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ) s) →
      RankinSelbergTheory.HasEulerProductFarRight P 1 F)
    (lF' : ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ') s) →
      RankinSelbergTheory.HasEulerProductFarRight P 1 F')
    (hs : ∀ w (x : ℤ × ℂ), χ.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0) :
    ∃ (a b E : ℂ → ℂ) (c C : ℂ) (A : ℝ), 0 < A ∧ Differentiable ℂ b ∧ b ≠ 0 ∧ (∀ s, E s = C * (A : ℂ) ^ (-s)) ∧
      (∀ s, F s * b s = a s * E s * F' (1 - s)) ∧ ∀ s,
        a s * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ Fintype.card (CP k) =
          c * b s * (Gammaℂ (s + 1 / 2))⁻¹ ^ Fintype.card (CP k) := by
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.jf1 hGA1) χ
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 1 1 χ (Hecke.one k).cusp one_pos one_pos hu u'
  have G := hab χ (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.finprod_epsilon_eq_const_mul_cpow hGA1) χ ε hε
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := fe1 G J dF dF' (lF P hP) (lF' Pd fun v s => by
    rw [hPd, hd, (LocalCoefficients.Det.parOps (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) 1 (ptV k v) χ).1])  cE
  obtain ⟨c, hc⟩ := gj1 χ hu G hs
  exact ⟨a, b, fun s => ∏ᶠ v, ε v s, c, C, A, hA, G.2.1, G.2.2.2.1, hE, hFE, hc⟩
end ModularityOverCMFields.GodementJacquetRankOne
namespace ModularityOverCMFields.Zz
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity ModularityOverCMFields.GodementJacquetRankOne
open AutomorphicTensorProduct (Isob cf satI)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledAbelianFunctionalEquation.functionalEquation_abelian : ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair := by
  intro k _ _ χ₁ χ₂ hU hinf hp
  have hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne := BaseChangeAndInduction.isobaricStrongMultiplicityOne_of_partialL_global RankinSelbergTheory.Main.part (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha)
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have u₁ : χ₁.Unitary := hU (cf χ₁ one_pos) (by simp)
  have u₂ : χ₂.Unitary := hU (cf χ₂ one_pos) (by simp)
  have d12 : χ₂ = χ₁.dual := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.dual_eq hGA1) hS χ₁ χ₂ u₁ u₂ hp
  have d21 : χ₁ = χ₂.dual := by rw [d12, Cusp.dual_dual]
  have s1 : ∀ w (x : ℤ × ℂ), χ₁.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0 := fun w x hx => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₂ w
    exact (inf_sh χ₁ χ₂ u₁ u₂ hinf w hx e).1
  have s2 : ∀ w (x : ℤ × ℂ), χ₂.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0 := fun w x hx => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₁ w
    exact (inf_sh χ₁ χ₂ u₁ u₂ hinf w e hx).2
  let w₀ : CP k := ⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩
  have D1 : ∀ t, ¬ RankinSelbergTheory.Du χ₁ (Hecke.one k).cusp t := fun t => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₁ w₀
    exact not_dual_trivial_character χ₁ w₀ e (s1 _ _ e).1 t
  have D2 : ∀ t, ¬ RankinSelbergTheory.Du χ₂ (Hecke.one k).cusp t := fun t => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₂ w₀
    exact not_dual_trivial_character χ₂ w₀ e (s2 _ _ e).1 t
  obtain ⟨F₁, dF₁, p₁, l₁⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.exists_lFunction_eulerProduct hGA1) χ₁ u₁ D1
  obtain ⟨F₂, dF₂, p₂, l₂⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.exists_lFunction_eulerProduct hGA1) χ₂ u₂ D2
  obtain ⟨a₁, b₁, E₁, c₁, C₁, A₁, hA₁, db₁, hb₁, hE₁, f₁, g₁⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.character_functional_equation_gamma hGA1) χ₁ χ₂ u₁ d12 dF₁ dF₂ l₁ l₂ s1
  obtain ⟨a₂, b₂, E₂, c₂, C₂, A₂, hA₂, db₂, hb₂, hE₂, f₂, g₂⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.character_functional_equation_gamma hGA1) χ₂ χ₁ u₂ d21 dF₂ dF₁ l₂ l₁ s2
  have hb : (fun s => b₁ s * b₂ s) ≠ 0 := fun h => by
    obtain ⟨s, e1, e2⟩ := ((TotallyRealModularity.ArchimedeanFactorCancellation.ev_ne db₁ hb₁ 0).and (TotallyRealModularity.ArchimedeanFactorCancellation.ev_ne db₂ hb₂ 0)).exists
    exact mul_ne_zero e1 e2 (congrFun h s)
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := fun s => F₁ s * F₂ s) (a := fun s => a₁ s * a₂ s)
    (b := fun s => b₁ s * b₂ s) (E := fun s => E₁ s * E₂ s) (H := fun _ => 1) (c := c₁ * c₂) (σ := 1) (C := C₁ * C₂)
    (A := A₁ * A₂) (d := 2 * Fintype.card (CP k)) (mul_pos hA₁ hA₂) (dF₁.mul dF₂) (db₁.mul db₂) hb
    (fun s => by
      rw [hE₁, hE₂, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA₁.le hA₂.le]; ring)
    (by norm_num) (fun s => by ring) (fun _ _ => one_ne_zero)
    (fun s => by linear_combination (F₂ s * b₂ s) * f₁ s + (a₁ s * E₁ s * F₂ (1 - s)) * f₂ s)
    (fun s _ => by
      have h1 := g₁ s
      have h2 := g₂ s
      generalize Fintype.card (CP k) = n at h1 h2 ⊢
      linear_combination (a₂ s * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ n) * h1 +
        (c₁ * b₁ s * (Gammaℂ (s + 1 / 2))⁻¹ ^ n) * h2)
  refine ⟨fun s => F₁ s * F₂ s, Λ, A₁ * A₂, w, dF₁.mul dF₂, dΛ, mul_pos hA₁ hA₂, hw, fun s hs => ?_,
    fun s hs => by rw [hpos s hs, ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.two_mul_card_complexPlaces₃], hfe⟩
  convert (p₁ s hs).mul (p₂ s hs) using 2 with v
  simp only [LocalLanglandsCorrespondence.parI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, parameterLFactorInv_add, mul_inv]
end ModularityOverCMFields.Zz
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.mainZOf₂ (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (hc : UnitarySimilitudeShimura.HasCoh) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (T : LocalLanglandsCorrespondence.ReciprocityTransport)
    (hs : TotallyRealFunctoriality.SmallExponentRigidity) (pg : TotallyRealModularity.PotentiallyGoodReduction) (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : IsobaricModularityOverCMFields → LGp → BigImageTrichotomyCM → HasseWeilCMField :=
  (BundledImplications.L.BundledPotentialModularity.mainZOf hGA1) (BundledImplications.L.BundledPotentialModularity.BundledAbelianFunctionalEquation.functionalEquation_abelian hGA1) pu hc I S C bw x2 tb w0 wt ex fa T hs pg no
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.exC' : SphericalBaseChangeExactCM := exC (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2'
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.modLiftOf (hL : ModularityLiftingOnePlaceBound) : ModLift :=
  L.trOf TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr RamanujanSelberg.up ModelFieldAutomorphy.genericPrimeOverModel_holds ModelFieldAutomorphy.formOverModelExists_holds
    (L.modularityLiftingCMFieldImplication_holds (L.potentialModularityOfLiftImplication_holds hL (weightZeroTempered_of_supercuspidalCorrespondence (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1)) L.quasiUnipotentInertia_holds L.fldL (L.liftingTargetOfGeneric_holds L.genOf)
      (L.bcL (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.exC' hGA1))
      (Z.localParameterDetOne_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds)) L.decomposedGenericPrimeAvoidsFinite_holds ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.potentialModularity_galoisCMField_of hGA1) (BundledImplications.L.BundledPotentialModularity.exC' hGA1)) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.bundled_conditional_consequence hGA1) (BundledImplications.L.BundledPotentialModularity.exC' hGA1)) imIrr TotallyRealModularity.cc)
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.finalZ (h : ModularityLiftingOnePlaceBound) (g : LGp) : HasseWeilCMField :=
  (BundledImplications.L.BundledPotentialModularity.mainZOf₂ hGA1) (BundledImplications.K.BundledLowRankResults.parU hGA1) hCoh (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)
    TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.op2.smF TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds ((BundledImplications.L.BundledPotentialModularity.modF hGA1 hCoh) h g) g bigImageTrichotomyCM_holds
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.finalE (h : ModularityLiftingOnePlaceBound) (g : LGp) : ModularityOverCMViaEndomorphismRing := (BundledImplications.L.BundledPotentialModularity.finalEnd hGA1 hCoh) (crit2 TotallyRealModularity.dn) h g
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace Q
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.Q.galK (h : Q.GaloisRepOverBaseField) : Q.GalK := Q.galKOf h
  (Q.bcB (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1))
  L.fldL L.genOf L.decomposedGenericPrimeAvoidsFinite_holds imIrr (Z.localParameterDetOne_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) HilbertGaloisRepresentation.patchG TotallyRealModularity.chebotarevDegreeOne_holds
end Q
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.galCMOf (h : Q.GaloisRepOverBaseField) : GaloisRepWeightZeroCMField := Q.trQ TotallyRealModularity.dn RamanujanSelberg.tr RamanujanSelberg.halfIntegralExponentsVanish_holds TotallyRealModularity.cc TotallyRealModularity.FontaineLaffaille.localCrystallineLiftSplit_holds TotallyRealModularity.mdlEx ((BundledImplications.L.BundledPotentialModularity.Q.galK hGA1) h)
end ModularityOverCMFields
end
