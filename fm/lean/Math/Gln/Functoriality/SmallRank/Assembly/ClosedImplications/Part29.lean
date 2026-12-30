import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part28
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.finalZ (h : ModularityLiftingOnePlaceBound) (g : LGp) : HasseWeilCMField :=
  (FurtherClosedImplications.PotentialModularityResults.mainZOf₂ hGA1) (ModusPonensForm.ConditionalMainTheorem.parU hGA1) hCoh (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)
    TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.recT (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.op2.smF TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds ((FurtherClosedImplications.PotentialModularityResults.modF hGA1 hCoh) h g) g bigImageTrichotomyCM_holds
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.finalE (h : ModularityLiftingOnePlaceBound) (g : LGp) : ModularityOverCMViaEndomorphismRing := (FurtherClosedImplications.PotentialModularityResults.finalEnd hGA1 hCoh) (crit2 TotallyRealModularity.dn) h g
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace Q
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.Q.galK (h : Q.GaloisRepOverBaseField) : Q.GalK := Q.galKOf h
  (Q.bcB (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1))
  L.fldL L.genOf L.decomposedGenericPrimeAvoidsFinite_holds imIrr (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) HilbertGaloisRepresentation.patchG TotallyRealModularity.chebotarevDegreeOne_holds
end Q
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.galCMOf (h : Q.GaloisRepOverBaseField) : GaloisRepWeightZeroCMField := Q.trQ TotallyRealModularity.dn RamanujanSelberg.tr RamanujanSelberg.halfIntegralExponentsVanish_holds TotallyRealModularity.cc TotallyRealModularity.FontaineLaffaille.localCrystallineLiftSplit_holds TotallyRealModularity.mdlEx ((FurtherClosedImplications.PotentialModularityResults.Q.galK hGA1) h)
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace TotallyRealModularity.ConductorDiscriminantProduct
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.EpsilonFactor₂.eps_m (π : Cusp k (Fin 2)) (ε : Pl k → ℂ → ℂ)
    (hε : ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s) (m : Pl k → ℝ)
    (hm : ∀ v, HasEpsilonExponent₂ π v (m v)) : (Function.support m).Finite ∧
    ∃ C : ℂ, ∀ s, ∏ᶠ v, ε v s = C * (((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ)) : ℂ) ^ (-s) := by
  set T := (ArchimedeanFactorCancellation.sph_ev π).toFinset
  have one : ∀ v ∉ T, ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s = 1 := fun v hv s => by
    have h : ¬ ¬ (nPsi (ptV k v) (psi (ptV k v)) = 0 ∧ (π.loc v).Sph) := fun h =>
      hv ((Set.Finite.mem_toFinset _).2 h)
    have h' := not_not.1 h
    exact LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 h'.1 ((FurtherClosedImplications.ModularityImplications.EpsilonProduct.unr_of hGA1) π h'.2)
  have sT : Function.support m ⊆ T := fun v hv => by
    by_contra h
    exact hv (m_zero (hm v) (one v h))
  refine ⟨T.finite_toSet.subset sT, ?_⟩
  choose c hc using hm
  refine ⟨∏ v ∈ T, c v, fun s => ?_⟩
  have e1 : ∏ᶠ v, ε v s = ∏ v ∈ T, ε v s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'
      exact hv ((hε v s).trans (one v hc' s))
  have e2 : ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v = ∏ v ∈ T, ((ptV k v).q : ℝ) ^ m v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'
      apply hv
      show ((ptV k v).q : ℝ) ^ m v = 1
      rw [show m v = 0 by by_contra h; exact hc' (sT h), Real.rpow_zero]
  rw [e1, e2]
  simp_rw [hε, hc, cpow_q]
  rw [Finset.prod_mul_distrib]
  congr 1
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.prod_nonneg fun v _ => Real.rpow_nonneg (by positivity) _)]
section
open WeilDeligneTheory.F
end
end TotallyRealModularity.ConductorDiscriminantProduct
namespace TotallyRealModularity
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.weightTwo_functional_equation_conductor : ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (π : Cusp k (Fin 2)) (m : Pl k → ℝ), QuaternionJacquetLanglands.IsWeightTwo π →
    π.IsCC (Hecke.one k) → (∀ v, HasEpsilonExponent₂ π v (m v)) → (Function.support m).Finite ∧
    ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (s / 2) *
        Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧ ∀ s, Λ (1 - s) = w * Λ s := by
  intro k _ _ π m hW hcc hm
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have hu : π.Unitary := hW.1
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := (FurtherClosedImplications.ModularityImplications.EpsilonProduct.local_lFactor_dual_epsilon_eq hGA1) π
  have sd : ∀ v : Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨hsupp, C, hE⟩ := (FurtherClosedImplications.ModularityImplications.EpsilonFactor₂.eps_m hGA1) π ε hε m hm
  have hA : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v := ConductorDiscriminantProduct.finprod_residueCard_rpow_pos₂ m
  set A : ℝ := ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v with hAdef
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := ArchimedeanFactorCancellation.functional_equation_identity G J hd dF lF cE
  obtain ⟨n, hI⟩ := ArchimedeanFactorCancellation.ind_pi π hW
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 2 π (Hecke.one k).cusp _ _ _ _ _ _ _ _ a b two_pos hu u' hI
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  have := ArchimedeanFactorCancellation.isEmpty_complexPlaces (k := k)
  simp only [Fin.prod_univ_two, RankinSelbergTheory.iR, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, add_zero,
    Bool.toNat_false, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.add_mod_right] at hg
  choose h σ hσ hh hY using fun w : RP k => ArchimedeanFactorCancellation.gammaReal_inv_mul_eq_gammaComplex_inv (n w % 2) (Nat.mod_lt _ two_pos)
  have eY : ∀ t : ℂ, t ≠ 1 / 2 → (∏ x, (t + 1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹ * (t + -1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹) =
      (∏ w, h w t) * (Gammaℂ (t + 1 / 2))⁻¹ ^ Fintype.card (RP k) := fun t ht => by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← (hY w t ht).2]; ring_nf
  have eY' : ∀ t : ℂ, 1 - t ≠ 1 / 2 →
      (∏ x, (1 - t - 1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹ * (1 - t - -1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹) =
      (∏ w, h w (1 - t)) * (Gammaℂ (1 - t + 1 / 2))⁻¹ ^ Fintype.card (RP k) := fun t ht => by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← (hY w (1 - t) ht).2]; ring_nf
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := ArchimedeanFactorCancellation.core (F := F) (a := a) (b := b) (E := fun s => ∏ᶠ v, ε v s)
    (H := fun t => ∏ w, h w t) (c := c) (σ := ∏ w, σ w) (C := C) (d := Fintype.card (RP k)) hA dF G.2.1 G.2.2.2.1
    hE (by rw [← Finset.prod_pow]; simp [hσ]) (fun s => by simp [hh, Finset.prod_mul_distrib])
    (fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (hY w s hs).1) hFE (fun s hs => by
      have h1 : 1 - s ≠ 1 / 2 := fun e => hs (by linear_combination -e)
      have := hg s
      rw [eY s hs, eY' s h1] at this
      exact this)
  refine ⟨hsupp, F, Λ, w, dF, dΛ, hw, fun s hs => (FurtherClosedImplications.ModularityImplications.EpsilonProduct.conv hGA1) π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, ArchimedeanFactorCancellation.card_realPlaces_eq_finrank₃], hfe⟩
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsA : EpsilonExponentFunctionalEquation := ⟨fun k _ => ConductorDiscriminantProduct.disc_psi k, (FurtherClosedImplications.ModularityImplications.weightTwo_functional_equation_conductor hGA1)⟩
end TotallyRealModularity
end
end
