import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GodementJacquetRankOne
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity TotallyRealModularity.ArchimedeanFactorCancellation
open AutomorphicComparison (Rp GLv)
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.jf1 [Fact CharCusp] (π : Cusp k (Fin 1)) : ∃ (P Pd : Pl k → Polynomial ℂ) (ε : Pl k → ℂ → ℂ),
    RankinSelbergTheory.AreFiniteLocalFactors π (Hecke.one k).cusp P Pd ε ∧
    (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s) ∧
    (∀ v s, (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (Cusp.par (ptV k v) π)) s) ∧
    ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s := by
  let c' : Cusp k (Fin 1) := (Hecke.one k).cusp
  have gp : ∀ v, GoodPsi (ptV k v) (psi (ptV k v)) := fun v => (WeilDeligneTheory.psi'.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k 1 π v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k 1 c' v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) 1 1 (π.loc v) (c'.loc v) (psi (ptV k v)) one_pos one_pos
    (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2
  have o : ∀ v, rec' (ptV k v) (Fin 1) (c'.loc v) = {((locOf (ptV k v)).one, 0)} := fun v => (ModusPonensForm.ArtinDedekindSatoTate.ParameterLemmas₂.one_par hGA1) (ptV k v)
  have R := fun v s => ((LocalCoefficients.recs (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)).1 (ptV k v)).pair 1 1 (π.loc v) (c'.loc v) (psi (ptV k v)) (P v)
    (Pd v) (ε v) one_pos one_pos (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (h v) s
  refine ⟨P, Pd, ε, h, fun v s => ?_, fun v s => ?_, fun v s => ?_⟩
  · refine (R v s).1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.2.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.unramified_parameter_of_spherical_gl_one (π : Cusp k (Fin 1)) {v : Pl k} (h : (π.loc v).Sph) : Unr (Cusp.par (ptV k v) π) :=
  ((LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) 1 (ptV k v) π).2.2.2.2.2.1).1 h
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.finprod_epsilon_eq_gl_one (π : Cusp k (Fin 1)) (ε : Pl k → ℂ → ℂ)
    (hε : ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s) :
    ∃ (C : ℂ) (A : ℝ), 0 < A ∧ ∀ s, ∏ᶠ v, ε v s = C * (A : ℂ) ^ (-s) := by
  set T := (finite_non_spherical_places_rank_one π).toFinset
  have e1 : ∀ s, ∏ᶠ v, ε v s = ∏ v ∈ T, ε v s := fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      rw [Set.Finite.coe_toFinset]
      intro hc
      exact hv ((hε v s).trans (LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 hc.1 ((FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.unramified_parameter_of_spherical_gl_one hGA1) π hc.2)))
  obtain ⟨C, A, hA, e⟩ := exists_multiset_prod_eq_mul_cpow T.val (fun v s => ε v s) fun v _ => by
    obtain ⟨c, A, hA, e⟩ := eps_shape (ptV k v) (Cusp.par (ptV k v) π)
    exact ⟨c, A, hA, fun s => (hε v s).trans (e s)⟩
  exact ⟨C, A⁻¹, inv_pos.2 hA, fun s => by rw [e1, ← flip_pow hA]; exact e s⟩
include hGA1 in
set_option maxHeartbeats 800000 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.hasProd_lFactor_gl_one [Fact CharCusp] (π : Cusp k (Fin 1)) (hu : π.Unitary) (hD : ∀ t, ¬ RankinSelbergTheory.Du π (Hecke.one k).cusp t) (P : Pl k → Polynomial ℂ)
    (hP : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s)
    (hN : ∀ v (s : ℂ), 1 ≤ s.re → (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0)
    {f : ℂ → ℂ} (df : Differentiable ℂ f) (hf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (f s) := by
  set S := (Filter.eventually_cofinite.1 (LocalHarmonicAnalysis.NumberFieldFlath.flath π).unr).toFinset
  have sph : ∀ v ∉ S, (π.loc v).Sph := fun v hv => by
    rw [Set.Finite.mem_toFinset] at hv
    exact (not_not.1 hv) _ (LocalCoefficients.locF_holds _ 1 π v).1
  have ex : ∀ v ∉ S, ∃ α : Fin 1 → ℂ, HeckeM (π.loc v) α ∧ sat (Cusp.par (ptV k v) π) = ms α := fun v hv => by
    obtain ⟨z, h1, -, h3⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) (x := ptV k v)
      (LocalCoefficients.locF_holds _ 1 π v).1.1 (sph v hv)
    exact ⟨_, h1, h3⟩
  choose! α hα using ex
  obtain ⟨L, dL, -, hL, -⟩ := (RankinSelbergTheory.Main.part k 1 1 π (Hecke.one k).cusp S α (fun _ _ => 1) one_pos one_pos hu
    BaseChangeAndInduction.Ar.one_unitary (fun v hv => (hα v hv).1) (fun v _ => AutomorphicTensorProduct.one_hecke (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) v)).1
    hD
  have fac : ∀ v ∉ S, ∀ t, RankinSelbergTheory.eul (α v) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v : ℂ) ^ (-t)) = ParameterLFactorInv (Cusp.par (ptV k v) π) t :=
    fun v hv t => by
      rw [parameterLFactorInv_eq_prod_sat_of_unr _ ((FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.unramified_parameter_of_spherical_gl_one hGA1) π (sph v hv)), (hα v hv).2, residueCard_cast_eq₄ v]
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
end ModularityOverCMFields.GodementJacquetRankOne
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GodementJacquetRankOne
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity
open AutomorphicTensorProduct (Isob cf satI)
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.sat_one {χ : Cusp k (Fin 1)} {v : AutomorphicTensorProduct.Pl k} (h : (χ.loc v).Sph) : ∃ α, AutomorphicTensorProduct.sat (χ.loc v) = {α} := by
  obtain ⟨z, h1, -, -⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) (x := ptV k v) (LocalCoefficients.locF_holds _ 1 χ v).1.1 h
  exact ⟨_, (AutomorphicTensorProduct.sat_of_hecke h1).trans (by simp [ms]; rfl)⟩
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.dual_eq (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (χ₁ χ₂ : Cusp k (Fin 1)) (u₁ : χ₁.Unitary) (u₂ : χ₂.Unitary)
    (h : ∀ᶠ v in cofinite, (satI ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v).prod = 1) : χ₂ = χ₁.dual := by
  have e := hS k {cf χ₂ one_pos} {cf χ₁.dual one_pos} (by simpa [AutomorphicTensorProduct.Unit] using u₂)
    (by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.Cusp.Unitary.dual u₁) (by
      filter_upwards [h, sph_ae χ₁, sph_ae χ₂, sph_ae χ₁.dual] with v hv a b c
      obtain ⟨α, hα⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.sat_one hGA1) a
      obtain ⟨β, hβ⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.sat_one hGA1) b
      have hd := BaseChangeAndInduction.sat_dual (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) χ₁ one_pos a c
      simp only [satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, Multiset.prod_add, hα, hβ,
        Multiset.prod_singleton] at hv
      simp only [satI, Multiset.singleton_bind, hβ, hd, hα, Multiset.map_singleton]
      rw [eq_inv_of_mul_eq_one_right hv])
  have e' := congrArg Subtype.val (Multiset.singleton_inj.1 e)
  exact eq_of_heq (Sigma.mk.inj_iff.1 e').2
end ModularityOverCMFields.GodementJacquetRankOne
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GodementJacquetRankOne
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity
open AutomorphicTensorProduct (Isob cf satI)
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.exists_lFunction_gl_one [Fact CharCusp] (χ : Cusp k (Fin 1)) (hu : χ.Unitary) (hD : ∀ t, ¬ RankinSelbergTheory.Du χ (Hecke.one k).cusp t) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) χ) s)⁻¹) (F s)) ∧
      ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ) s) →
        RankinSelbergTheory.HasEulerProductFarRight P 1 F := by
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, -, -⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.jf1 hGA1) χ
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 1 1 χ (Hecke.one k).cusp P Pd ε one_pos one_pos hu u' J).1 hD
  refine ⟨F, dF, fun s hs => (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.hasProd_lFactor_gl_one hGA1) χ hu hD P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 1 1 χ (Hecke.one k).cusp P Pd ε one_pos one_pos hu u' J v s hs) dF lF s hs, fun P' hP' => ?_⟩
  obtain ⟨x, h⟩ := lF
  exact ⟨x, fun s hs => by simpa only [hP, hP'] using h s hs⟩
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.functional_equation_gl_one [Fact CharCusp] [IsCMField k] (χ χ' : Cusp k (Fin 1)) (hu : χ.Unitary) (hd : χ' = χ.dual) {F F' : ℂ → ℂ}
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
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.jf1 hGA1) χ
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 1 1 χ (Hecke.one k).cusp one_pos one_pos hu u'
  have G := hab χ (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.finprod_epsilon_eq_gl_one hGA1) χ ε hε
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := fe1 G J dF dF' (lF P hP) (lF' Pd fun v s => by
    rw [hPd, hd, (LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) 1 (ptV k v) χ).1])  cE
  obtain ⟨c, hc⟩ := gj1 χ hu G hs
  exact ⟨a, b, fun s => ∏ᶠ v, ε v s, c, C, A, hA, G.2.1, G.2.2.2.1, hE, hFE, hc⟩
end ModularityOverCMFields.GodementJacquetRankOne
namespace ModularityOverCMFields.Zz
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity ModularityOverCMFields.GodementJacquetRankOne
open AutomorphicTensorProduct (Isob cf satI)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.AbelianFunctionalEquation.functionalEquation_abelian : ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair := by
  intro k _ _ χ₁ χ₂ hU hinf hp
  have hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne := BaseChangeAndInduction.isobaricStrongMultiplicityOne_of_partialL_global RankinSelbergTheory.Main.part (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha)
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have u₁ : χ₁.Unitary := hU (cf χ₁ one_pos) (by simp)
  have u₂ : χ₂.Unitary := hU (cf χ₂ one_pos) (by simp)
  have d12 : χ₂ = χ₁.dual := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.dual_eq hGA1) hS χ₁ χ₂ u₁ u₂ hp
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
  obtain ⟨F₁, dF₁, p₁, l₁⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.exists_lFunction_gl_one hGA1) χ₁ u₁ D1
  obtain ⟨F₂, dF₂, p₂, l₂⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.exists_lFunction_gl_one hGA1) χ₂ u₂ D2
  obtain ⟨a₁, b₁, E₁, c₁, C₁, A₁, hA₁, db₁, hb₁, hE₁, f₁, g₁⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.functional_equation_gl_one hGA1) χ₁ χ₂ u₁ d12 dF₁ dF₂ l₁ l₂ s1
  obtain ⟨a₂, b₂, E₂, c₂, C₂, A₂, hA₂, db₂, hb₂, hE₂, f₂, g₂⟩ := (FurtherClosedImplications.PotentialModularityResults.GodementJacquetRankOne.functional_equation_gl_one hGA1) χ₂ χ₁ u₂ d21 dF₂ dF₁ l₂ l₁ s2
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
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.mainZOf₂ (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (hc : UnitarySimilitudeShimura.HasCoh) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (T : LocalLanglandsCorrespondence.ReciprocityTransport)
    (hs : TotallyRealFunctoriality.SmallExponentRigidity) (pg : TotallyRealModularity.PotentiallyGoodReduction) (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : IsobaricModularityOverCMFields → LGp → BigImageTrichotomyCM → HasseWeilCMField :=
  (FurtherClosedImplications.PotentialModularityResults.mainZOf hGA1) (FurtherClosedImplications.PotentialModularityResults.AbelianFunctionalEquation.functionalEquation_abelian hGA1) pu hc I S C bw x2 tb w0 wt ex fa T hs pg no
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.exC' : SphericalBaseChangeExactCM := exC (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.recT (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2'
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.modLiftOf (hL : ModularityLiftingOnePlaceBound) : ModLift :=
  L.trOf TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr RamanujanSelberg.up ModelFieldAutomorphy.genericPrimeOverModel_holds ModelFieldAutomorphy.formOverModelExists_holds
    (L.modularityLiftingCMFieldImplication_holds (L.potentialModularityOfLiftImplication_holds hL (weightZeroTempered_of_supercuspidalCorrespondence (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1)) L.quasiUnipotentInertia_holds L.fldL (L.liftingTargetOfGeneric_holds L.genOf)
      (L.bcL (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.exC' hGA1))
      (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds)) L.decomposedGenericPrimeAvoidsFinite_holds ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.potentialModularity_galoisCM hGA1) (FurtherClosedImplications.PotentialModularityResults.exC' hGA1)) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.closed_statement_of_hypothesis hGA1) (FurtherClosedImplications.PotentialModularityResults.exC' hGA1)) imIrr TotallyRealModularity.cc)
end ModularityOverCMFields
end
