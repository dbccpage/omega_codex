import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part22
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (Isob cf satI)
end ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
namespace ModularityOverCMFields.Zz
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (Isob cf satI)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledAbelianFunctionalEquation.feC (hab : ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair) : FEc := by
  intro k _ _ A hU hr hinf hp
  rcases ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.shape A hr with ⟨π, rfl⟩ | ⟨χ₁, χ₂, rfl⟩
  · have hu : π.Unitary := hU _ (Multiset.mem_singleton_self _)
    have hcc : π.IsCC (Hecke.one k) := TotallyRealModularity.cc k 2 π two_pos hu (hp.mono fun v h => by
      show (AutomorphicTensorProduct.sat (π.loc v)).prod = 1
      simpa [AutomorphicTensorProduct.satI] using h)
    have hi : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2} := fun w => by
      have e1 := hinf w.1.embedding
      have e2 := hinf (ComplexEmbedding.conjugate w.1.embedding)
      simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at e1 e2
      rw [RankinSelbergTheory.UnitaryExponents.inf_emb] at e1
      rw [RankinSelbergTheory.UnitaryExponents.inf_conj] at e2
      exact ⟨e1, e2⟩
    obtain ⟨L, Λ, A', w, h1, h2, h3, h4, h5, h6, h7⟩ := (BundledImplications.L.BundledPotentialModularity.RankTwoIsobaricFunctionalEquation.cusp_functional_equation₂ hGA1) π hu hcc hi
    have e : ∀ v : TotallyRealModularity.Pl k, LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) {cf π two_pos} = Cusp.par (ptV k v) π := fun v => by
      simp [LocalLanglandsCorrespondence.parI]
    exact ⟨L, Λ, A', w, h1, h2, h3, h4, fun s hs => by simpa only [e] using h5 s hs, h6, h7⟩
  · exact hab k χ₁ χ₂ hU hinf hp
end ModularityOverCMFields.Zz
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.mainZOf (hab : RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (hc : UnitarySimilitudeShimura.HasCoh) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (T : LocalLanglandsCorrespondence.ReciprocityTransport)
    (hs : TotallyRealFunctoriality.SmallExponentRigidity) (pg : TotallyRealModularity.PotentiallyGoodReduction) (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : IsobaricModularityOverCMFields → LGp → BigImageTrichotomyCM → HasseWeilCMField :=
  mainZOf' ((BundledImplications.L.BundledPotentialModularity.BundledAbelianFunctionalEquation.feC hGA1) hab) pu hc I S C bw x2 tb w0 wt ex fa T hs pg no
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GodementJacquetRankOne
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity TotallyRealModularity.ArchimedeanFactorCancellation
open AutomorphicComparison (Rp GLv)
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.jf1 [Fact CharCusp] (π : Cusp k (Fin 1)) : ∃ (P Pd : Pl k → Polynomial ℂ) (ε : Pl k → ℂ → ℂ),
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
  have o : ∀ v, rec' (ptV k v) (Fin 1) (c'.loc v) = {((locOf (ptV k v)).one, 0)} := fun v => (BundledImplications.K.AuxiliaryResults.AuxiliaryParameter.one_par hGA1) (ptV k v)
  have R := fun v s => ((LocalCoefficients.recs (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)).1 (ptV k v)).pair 1 1 (π.loc v) (c'.loc v) (psi (ptV k v)) (P v)
    (Pd v) (ε v) one_pos one_pos (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (h v) s
  refine ⟨P, Pd, ε, h, fun v s => ?_, fun v s => ?_, fun v s => ?_⟩
  · refine (R v s).1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.2.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.unramified_parameter_of_spherical (π : Cusp k (Fin 1)) {v : Pl k} (h : (π.loc v).Sph) : Unr (Cusp.par (ptV k v) π) :=
  ((LocalCoefficients.Det.parOps (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) 1 (ptV k v) π).2.2.2.2.2.1).1 h
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.finprod_epsilon_eq_const_mul_cpow (π : Cusp k (Fin 1)) (ε : Pl k → ℂ → ℂ)
    (hε : ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s) :
    ∃ (C : ℂ) (A : ℝ), 0 < A ∧ ∀ s, ∏ᶠ v, ε v s = C * (A : ℂ) ^ (-s) := by
  set T := (finite_non_spherical_places_rank_one π).toFinset
  have e1 : ∀ s, ∏ᶠ v, ε v s = ∏ v ∈ T, ε v s := fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      rw [Set.Finite.coe_toFinset]
      intro hc
      exact hv ((hε v s).trans (LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 hc.1 ((BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.unramified_parameter_of_spherical hGA1) π hc.2)))
  obtain ⟨C, A, hA, e⟩ := exists_multiset_prod_eq_mul_cpow T.val (fun v s => ε v s) fun v _ => by
    obtain ⟨c, A, hA, e⟩ := eps_shape (ptV k v) (Cusp.par (ptV k v) π)
    exact ⟨c, A, hA, fun s => (hε v s).trans (e s)⟩
  exact ⟨C, A⁻¹, inv_pos.2 hA, fun s => by rw [e1, ← flip_pow hA]; exact e s⟩
include hGA1 in
set_option maxHeartbeats 800000 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.hasProd_parameterLFactorInv_inv [Fact CharCusp] (π : Cusp k (Fin 1)) (hu : π.Unitary) (hD : ∀ t, ¬ RankinSelbergTheory.Du π (Hecke.one k).cusp t) (P : Pl k → Polynomial ℂ)
    (hP : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s)
    (hN : ∀ v (s : ℂ), 1 ≤ s.re → (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0)
    {f : ℂ → ℂ} (df : Differentiable ℂ f) (hf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (f s) := by
  set S := (Filter.eventually_cofinite.1 (LocalHarmonicAnalysis.NumberFieldFlath.flath π).unr).toFinset
  have sph : ∀ v ∉ S, (π.loc v).Sph := fun v hv => by
    rw [Set.Finite.mem_toFinset] at hv
    exact (not_not.1 hv) _ (LocalCoefficients.locF_holds _ 1 π v).1
  have ex : ∀ v ∉ S, ∃ α : Fin 1 → ℂ, HeckeM (π.loc v) α ∧ sat (Cusp.par (ptV k v) π) = ms α := fun v hv => by
    obtain ⟨z, h1, -, h3⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)) (x := ptV k v)
      (LocalCoefficients.locF_holds _ 1 π v).1.1 (sph v hv)
    exact ⟨_, h1, h3⟩
  choose! α hα using ex
  obtain ⟨L, dL, -, hL, -⟩ := (RankinSelbergTheory.Main.part k 1 1 π (Hecke.one k).cusp S α (fun _ _ => 1) one_pos one_pos hu
    BaseChangeAndInduction.Ar.one_unitary (fun v hv => (hα v hv).1) (fun v _ => AutomorphicTensorProduct.one_hecke (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) v)).1
    hD
  have fac : ∀ v ∉ S, ∀ t, RankinSelbergTheory.eul (α v) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v : ℂ) ^ (-t)) = ParameterLFactorInv (Cusp.par (ptV k v) π) t :=
    fun v hv t => by
      rw [parameterLFactorInv_eq_prod_sat_of_unr _ ((BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.unramified_parameter_of_spherical hGA1) π (sph v hv)), (hα v hv).2, residueCard_cast_eq₄ v]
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
theorem _root_.BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.sat_one {χ : Cusp k (Fin 1)} {v : AutomorphicTensorProduct.Pl k} (h : (χ.loc v).Sph) : ∃ α, AutomorphicTensorProduct.sat (χ.loc v) = {α} := by
  obtain ⟨z, h1, -, -⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)) (x := ptV k v) (LocalCoefficients.locF_holds _ 1 χ v).1.1 h
  exact ⟨_, (AutomorphicTensorProduct.sat_of_hecke h1).trans (by simp [ms]; rfl)⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.dual_eq (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (χ₁ χ₂ : Cusp k (Fin 1)) (u₁ : χ₁.Unitary) (u₂ : χ₂.Unitary)
    (h : ∀ᶠ v in cofinite, (satI ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v).prod = 1) : χ₂ = χ₁.dual := by
  have e := hS k {cf χ₂ one_pos} {cf χ₁.dual one_pos} (by simpa [AutomorphicTensorProduct.Unit] using u₂)
    (by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.Cusp.Unitary.dual u₁) (by
      filter_upwards [h, sph_ae χ₁, sph_ae χ₂, sph_ae χ₁.dual] with v hv a b c
      obtain ⟨α, hα⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.sat_one hGA1) a
      obtain ⟨β, hβ⟩ := (BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.sat_one hGA1) b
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
