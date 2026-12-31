import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace TotallyRealModularity.ArchimedeanFactorCancellation
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledEpsilonProduct.exists_lFactor_epsilon_data [Fact CharCusp] (π : Cusp k (Fin 2)) : ∃ (P Pd : Pl k → Polynomial ℂ) (ε : Pl k → ℂ → ℂ),
    RankinSelbergTheory.AreFiniteLocalFactors π (Hecke.one k).cusp P Pd ε ∧
    (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s) ∧
    (∀ v s, (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (Cusp.par (ptV k v) π)) s) ∧
    ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s := by
  let c' : Cusp k (Fin 1) := (Hecke.one k).cusp
  have gp : ∀ v, GoodPsi (ptV k v) (psi (ptV k v)) := fun v => (WeilDeligneTheory.psi'.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k 2 π v (psi (ptV k v)) two_pos (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k 1 c' v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) 2 1 (π.loc v) (c'.loc v) (psi (ptV k v)) two_pos one_pos
    (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2
  have o : ∀ v, rec' (ptV k v) (Fin 1) (c'.loc v) = {((locOf (ptV k v)).one, 0)} := fun v => (BundledImplications.K.AuxiliaryResults.AuxiliaryParameter.one_par hGA1) (ptV k v)
  have R := fun v s => ((LocalCoefficients.recs (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)).1 (ptV k v)).pair 2 1 (π.loc v) (c'.loc v) (psi (ptV k v)) (P v)
    (Pd v) (ε v) two_pos one_pos (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (h v) s
  refine ⟨P, Pd, ε, h, fun v s => ?_, fun v s => ?_, fun v s => ?_⟩
  · refine (R v s).1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.2.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledEpsilonProduct.unr_of (π : Cusp k (Fin 2)) {v : Pl k} (h : (π.loc v).Sph) : Unr (Cusp.par (ptV k v) π) :=
  ((LocalCoefficients.Det.parOps (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) 2 (ptV k v) π).2.2.2.2.2.1).1 h
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledEpsilonProduct.eps_prod (π : Cusp k (Fin 2)) (ε : Pl k → ℂ → ℂ)
    (hε : ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s) :
    ∃ (C : ℂ) (A : ℝ), 0 < A ∧ ∀ s, ∏ᶠ v, ε v s = C * (A : ℂ) ^ (-s) := by
  set T := (sph_ev π).toFinset
  have e1 : ∀ s, ∏ᶠ v, ε v s = ∏ v ∈ T, ε v s := fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      rw [Set.Finite.coe_toFinset]
      intro hc
      exact hv ((hε v s).trans (LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 hc.1 ((BundledImplications.L.BundledModularity.BundledEpsilonProduct.unr_of hGA1) π hc.2)))
  obtain ⟨C, A, hA, e⟩ := exists_multiset_prod_eq_mul_cpow T.val (fun v s => ε v s) fun v _ => by
    obtain ⟨c, A, hA, e⟩ := eps_shape (ptV k v) (Cusp.par (ptV k v) π)
    exact ⟨c, A, hA, fun s => (hε v s).trans (e s)⟩
  exact ⟨C, A⁻¹, inv_pos.2 hA, fun s => by rw [e1, ← flip_pow hA]; exact e s⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledEpsilonProduct.conv [Fact CharCusp] (π : Cusp k (Fin 2)) (hu : π.Unitary) (P : Pl k → Polynomial ℂ)
    (hP : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s)
    (hN : ∀ v (s : ℂ), 1 ≤ s.re → (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0)
    {f : ℂ → ℂ} (df : Differentiable ℂ f) (hf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (f s) := by
  set S := (Filter.eventually_cofinite.1 (LocalHarmonicAnalysis.NumberFieldFlath.flath π).unr).toFinset
  have sph : ∀ v ∉ S, (π.loc v).Sph := fun v hv => by
    rw [Set.Finite.mem_toFinset] at hv
    exact (not_not.1 hv) _ (LocalCoefficients.locF_holds _ 2 π v).1
  have ex : ∀ v ∉ S, ∃ α : Fin 2 → ℂ, HeckeM (π.loc v) α ∧ sat (Cusp.par (ptV k v) π) = ms α := fun v hv => by
    obtain ⟨z, h1, -, h3⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)) (x := ptV k v)
      (LocalCoefficients.locF_holds _ 2 π v).1.1 (sph v hv)
    exact ⟨_, h1, h3⟩
  choose! α hα using ex
  obtain ⟨L, dL, -, hL, -⟩ := (RankinSelbergTheory.Main.part k 2 1 π (Hecke.one k).cusp S α (fun _ _ => 1) two_pos one_pos hu
    BaseChangeAndInduction.Ar.one_unitary (fun v hv => (hα v hv).1) (fun v _ => AutomorphicTensorProduct.one_hecke (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) v)).1
    (fun t ⟨h, _⟩ => by omega)
  have fac : ∀ v ∉ S, ∀ t, RankinSelbergTheory.eul (α v) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v : ℂ) ^ (-t)) = ParameterLFactorInv (Cusp.par (ptV k v) π) t :=
    fun v hv t => by
      rw [parameterLFactorInv_eq_prod_sat_of_unr _ ((BundledImplications.L.BundledModularity.BundledEpsilonProduct.unr_of hGA1) π (sph v hv)), (hα v hv).2, residueCard_cast_eq₄ v]
      simp only [RankinSelbergTheory.eul, ms, mul_one, Multiset.map_map, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_one, Function.comp_def]
      rfl
  obtain ⟨M, hMdef⟩ : ∃ M : ℂ → ℂ, M = fun t => L t * ∏ v ∈ S, ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹ :=
    ⟨_, rfl⟩
  have hM : ∀ t : ℂ, 1 < t.re → HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹) (M t) := fun t ht => by
    have e : (fun v : {v // v ∉ S} => ((P v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹) =
        fun v => (RankinSelbergTheory.eul (α v.1) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹ :=
      funext fun v => by rw [fac v.1 v.2 t, hP]
    have h2 : HasProd (fun v : {v // v ∉ S} => ((P v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹) (L t) := by
      rw [e]; exact hL t ht
    rw [hMdef]
    show HasProd _ (L t * _)
    rw [mul_comm]
    exact (Finset.hasProd S (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹)).mul_compl h2
  have q0' : ∀ v : Pl k, (SymplecticTransfer.qv v : ℂ) ≠ 0 := fun v => by rw [← residueCard_cast_eq₄]; exact q0 _
  have dM : DifferentiableOn ℂ M {t | 1 < t.re} := by
    rw [hMdef]
    exact fun t ht => (dL t).mul (DifferentiableAt.fun_finsetProd fun v _ => ((P v).differentiable.differentiableAt.comp t
      ((differentiableAt_id.neg).const_cpow (Or.inl (q0' v)))).inv (hN v t (le_of_lt ht))) |>.differentiableWithinAt
  obtain ⟨x₀, hx⟩ := hf
  have U : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have ev : (f - M) =ᶠ[𝓝 (((max x₀ 1 + 1 : ℝ)) : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show max x₀ 1 < (((max x₀ 1 + 1 : ℝ)) : ℂ).re by simp)] with t ht
    obtain ⟨a, ha, e⟩ := hx t (lt_of_le_of_lt (le_max_left _ _) ht)
    have := ha.unique (hM t (lt_of_le_of_lt (le_max_right _ _) ht))
    simp [e, this]
  have eq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((df.differentiableOn.sub dM).analyticOnNhd U) (convex_halfSpace_re_gt 1).isPreconnected
    (show (((max x₀ 1 + 1 : ℝ)) : ℂ) ∈ {t : ℂ | 1 < t.re} by simp) ev
  have e1 : f s = M s := sub_eq_zero.1 (eq hs)
  rw [e1]
  convert hM s hs using 2 with v
  rw [hP]
end TotallyRealModularity.ArchimedeanFactorCancellation
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace TotallyRealModularity
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.bundled_weightTwo_functionalEquation : WeightTwoFunctionalEquation := by
  intro k _ _ π hW hcc
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have hu : π.Unitary := hW.1
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := (BundledImplications.L.BundledModularity.BundledEpsilonProduct.exists_lFactor_epsilon_data hGA1) π
  have sd : ∀ v : Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := (BundledImplications.L.BundledModularity.BundledEpsilonProduct.eps_prod hGA1) π ε hε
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
  refine ⟨F, Λ, A, w, dF, dΛ, hA, hw, fun s hs => (BundledImplications.L.BundledModularity.BundledEpsilonProduct.conv hGA1) π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, ArchimedeanFactorCancellation.card_realPlaces_eq_finrank₃], hfe⟩
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl Cusp UC resP)
open AutomorphicTensorProduct (und fd cf)
open WeilDeligneTheory (ptV Z mv)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.ConstantTraceCosets
variable {k K : Fld} [NumberField k] [NumberField K]
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledBaseChangeLemmas.bc (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) [IsTotallyReal k]
    [IsTotallyReal K] (h : k ≤ K) (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π)
    (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) :
    ∃ πK : Cusp K (Fin 2), QuaternionJacquetLanglands.IsWeightTwo πK ∧ (∀ w, Good (W.map (incl h)) w → (πK.loc w).Sph ∧ RamanujanSelberg.satR πK w = sE (W.map (incl h)) w) ∧
      ∀ v w, AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w → AutomorphicRepresentationsGL.Cusp.par (ptV K w) πK =
        resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) := by
  obtain ⟨πK, hK, hMK⟩ := mf K (W.map (incl h))
  refine ⟨πK, hK, hMK, ?_⟩
  let u : UC k := ⟨⟨2, π⟩, two_pos, hW.1⟩
  let uK : UC K := ⟨⟨2, πK⟩, two_pos, hK.1⟩
  obtain ⟨S, uS, hR⟩ := C.c6_totallyReal k K h ‹_› u
  have key := (BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.res_key hGA1) h u uS hR
  have e1 : Bx.toI S = {cf πK two_pos} := sm K _ _ (Bx.unitary_toI₂ S)
    (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact hK.1) (by
      filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (gm k W).2, (gm K (W.map (incl h))).2] with w a b
      refine (key w (hM _ a).1).2.trans ?_
      rw [Bx.satI_singleton₂]
      have c1 : AutomorphicTensorProduct.sat (π.loc (und h w)) = sE W (und h w) := (hM _ a).2
      have c2 : AutomorphicTensorProduct.sat (πK.loc w) = sE (W.map (incl h)) w := (hMK w b).2
      rw [c2, frobeniusRoots_map_eq_pow B X T h W w a b]
      exact congrArg (Multiset.map _) c1)
  have c1 : Multiset.card S = 1 := by
    have := congrArg Multiset.card e1
    simpa [Bx.toI] using this
  obtain ⟨p, rfl⟩ := Multiset.card_eq_one.1 c1
  have e2 : TotallyRealFunctoriality.ofUnitaryCusp p.1 = cf πK two_pos := by simpa [Bx.toI] using e1
  have e3 : p.1 = uK := by
    have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, πK⟩ : Σ n : ℕ, Cusp K (Fin n)) := congrArg Subtype.val e2
    exact Subtype.ext e0
  have e4 : p.2 = 0 := uS p (Multiset.mem_singleton_self _)
  obtain ⟨p1, p2⟩ := p
  obtain rfl : p1 = uK := e3
  obtain rfl : p2 = 0 := e4
  intro v w o
  have := hR.1 v w o
  simpa [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, SymmetricPowerDeduction.Loc.shift] using this
end TotallyRealModularity.ConstantTraceCosets
end
end
