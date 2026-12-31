import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part05
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part24
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part25
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.PairFunctionalEquation₂
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity
open ModularityOverCMFields.RankTwoIsobaricFunctionalEquation ModularityOverCMFields.GodementJacquetRankOne
open AutomorphicTensorProduct (Isob cf satI)
variable {k : Fld} [NumberField k]
include hGA1 in
set_option maxHeartbeats 800000 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.cusp_functional_equation_finprod [IsCMField k] (π : Cusp k (Fin 2)) (hu : π.Unitary) (hcc : π.IsCC (Hecke.one k))
    (hinf : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2}) (m : Pl k → ℝ)
    (hm : ∀ v, HasEpsilonExponent₂ π v (m v)) : (Function.support m).Finite ∧
    ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧
      ∀ s, Λ (1 - s) = w * Λ s := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have := empty_case (k := k)
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := (BundledImplications.L.BundledModularity.BundledEpsilonProduct.exists_lFactor_epsilon_data hGA1) π
  have sd : ∀ v : TotallyRealModularity.Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (TotallyRealModularity.ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨hsupp, C, hE⟩ := (BundledImplications.L.BundledModularity.BundledEpsilonFactor.eps_m hGA1) π ε hε m hm
  have hA : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v := ConductorDiscriminantProduct.finprod_residueCard_rpow_pos₂ m
  set A : ℝ := ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v with hAdef
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := TotallyRealModularity.ArchimedeanFactorCancellation.functional_equation_identity G J hd dF lF cE
  choose pa hpa hI using ind_ex π
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 2 π (Hecke.one k).cusp (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w i => (pa w i).1) (fun w i => (pa w i).2) _ _ _ _ a b two_pos hu u' ⟨fun w => isEmptyElim w, hI⟩
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, add_zero] at hg
  choose h σ hσ hh hY using fun w => gam_cplx (pa w) (by rw [← hpa w]; exact (hinf w).1) (by rw [← hpa w]; exact (hinf w).2)
  have eY : ∀ t : ℂ, t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (t + (pa w i).2)) =
      (∏ w, h w t) * (Gammaℂ (t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w t ht).2.1
  have eY' : ∀ t : ℂ, 1 - t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (1 - t - (pa w i).2)) =
      (∏ w, h w (1 - t)) * (Gammaℂ (1 - t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w (1 - t) ht).2.2
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := F) (a := a) (b := b) (E := fun s => ∏ᶠ v, ε v s)
    (H := fun t => ∏ w, h w t) (c := c) (σ := ∏ w, σ w) (C := C) (d := 2 * Fintype.card (CP k)) hA dF G.2.1 G.2.2.2.1
    hE (by rw [← Finset.prod_pow]; simp [hσ]) (fun s => by simp [hh, Finset.prod_mul_distrib])
    (fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (hY w s hs).1) hFE (fun s hs => by
      have h1 : 1 - s ≠ 1 / 2 := fun e => hs (by linear_combination -e)
      have := hg s
      rw [eY s hs, eY' s h1] at this
      exact this)
  refine ⟨hsupp, F, Λ, w, dF, dΛ, hw, fun s hs => (BundledImplications.L.BundledModularity.BundledEpsilonProduct.conv hGA1) π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, two_mul_card_complexPlaces₃], hfe⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.character_functional_equation_epsilon [Fact CharCusp] [IsCMField k] (χ χ' : Cusp k (Fin 1)) (hu : χ.Unitary) (hd : χ' = χ.dual) {F F' : ℂ → ℂ}
    (dF : Differentiable ℂ F) (dF' : Differentiable ℂ F')
    (lF : ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ) s) →
      RankinSelbergTheory.HasEulerProductFarRight P 1 F)
    (lF' : ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ') s) →
      RankinSelbergTheory.HasEulerProductFarRight P 1 F')
    (hs : ∀ w (x : ℤ × ℂ), χ.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0) :
    ∃ (a b E : ℂ → ℂ) (c : ℂ), Differentiable ℂ b ∧ b ≠ 0 ∧
      (∀ s, E s = ∏ᶠ v, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ) s) ∧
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
  exact ⟨a, b, fun s => ∏ᶠ v, ε v s, c, G.2.1, G.2.2.2.1, fun s => finprod_congr fun v => hε v s, hFE, hc⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.character_epsilon_eq_one_of_not_mem (χ : Cusp k (Fin 1)) {v : Pl k} (h : v ∉ (finite_non_spherical_places_rank_one χ).toFinset) (s : ℂ) :
    epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ) s = 1 := by
  rw [Set.Finite.mem_toFinset] at h
  have hc := not_not.1 h
  exact LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 hc.1 ((BundledImplications.L.BundledPotentialModularity.GodementJacquetRankOne.unramified_parameter_of_spherical hGA1) χ hc.2)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.eps_pair (χ₁ χ₂ : Cusp k (Fin 1)) (m : Pl k → ℝ)
    (hm : ∀ v, HasIsobaricEpsilonExponent ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v (m v)) : (Function.support m).Finite ∧
    ∃ C : ℂ, ∀ s, (∏ᶠ v, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ₁) s) *
      (∏ᶠ v, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ₂) s) =
      C * (((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ)) : ℂ) ^ (-s) := by
  have sp : ∀ (v : Pl k) s, epsPsi (ptV k v) (psi (ptV k v)) (LocalLanglandsCorrespondence.parI (ptV k v) ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k)) s =
      epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ₁) s * epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ₂) s :=
    fun v s => by rw [par_pair]; simp [epsPsi]
  obtain ⟨h1, C, h2⟩ := eps_g (fun v => LocalLanglandsCorrespondence.parI (ptV k v) ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k))
    ((finite_non_spherical_places_rank_one χ₁).toFinset ∪ (finite_non_spherical_places_rank_one χ₂).toFinset) (fun v hv s => by
      rw [Finset.mem_union, not_or] at hv
      rw [sp, (BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.character_epsilon_eq_one_of_not_mem hGA1) χ₁ hv.1, (BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.character_epsilon_eq_one_of_not_mem hGA1) χ₂ hv.2, one_mul]) m hm
  refine ⟨h1, C, fun s => ?_⟩
  rw [← h2 s, ← finprod_mul_distrib]
  · exact finprod_congr fun v => (sp v s).symm
  · exact (finite_non_spherical_places_rank_one χ₁).subset fun v hv h => hv ((BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.character_epsilon_eq_one_of_not_mem hGA1) χ₁ (by rw [Set.Finite.mem_toFinset]; exact fun c => c h) s)
  · exact (finite_non_spherical_places_rank_one χ₂).subset fun v hv h => hv ((BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.character_epsilon_eq_one_of_not_mem hGA1) χ₂ (by rw [Set.Finite.mem_toFinset]; exact fun c => c h) s)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.pair_functional_equation_finprod [IsCMField k] (χ₁ χ₂ : Cusp k (Fin 1)) (hU : AutomorphicTensorProduct.Unit ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k))
    (hinf : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) φ = {1 / 2, -1 / 2})
    (hp : ∀ᶠ v in Filter.cofinite, (satI ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v).prod = 1) (m : Pl k → ℝ)
    (hm : ∀ v, HasIsobaricEpsilonExponent ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v (m v)) : (Function.support m).Finite ∧
    ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k =>
      (ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k)) s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 0 < s.re → Λ s = ((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (s / 2) *
      Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧ ∀ s, Λ (1 - s) = w * Λ s := by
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
  obtain ⟨a₁, b₁, E₁, c₁, db₁, hb₁, hE₁, f₁, g₁⟩ := (BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.character_functional_equation_epsilon hGA1) χ₁ χ₂ u₁ d12 dF₁ dF₂ l₁ l₂ s1
  obtain ⟨a₂, b₂, E₂, c₂, db₂, hb₂, hE₂, f₂, g₂⟩ := (BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.character_functional_equation_epsilon hGA1) χ₂ χ₁ u₂ d21 dF₂ dF₁ l₂ l₁ s2
  obtain ⟨hsupp, C, hC⟩ := (BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.eps_pair hGA1) χ₁ χ₂ m hm
  have hA : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v := ConductorDiscriminantProduct.finprod_residueCard_rpow_pos₂ m
  set A : ℝ := ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v with hAdef
  have hb : (fun s => b₁ s * b₂ s) ≠ 0 := fun h => by
    obtain ⟨s, e1, e2⟩ := ((TotallyRealModularity.ArchimedeanFactorCancellation.ev_ne db₁ hb₁ 0).and (TotallyRealModularity.ArchimedeanFactorCancellation.ev_ne db₂ hb₂ 0)).exists
    exact mul_ne_zero e1 e2 (congrFun h s)
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := fun s => F₁ s * F₂ s) (a := fun s => a₁ s * a₂ s)
    (b := fun s => b₁ s * b₂ s) (E := fun s => E₁ s * E₂ s) (H := fun _ => 1) (c := c₁ * c₂) (σ := 1) (C := C)
    (A := A) (d := 2 * Fintype.card (CP k)) hA (dF₁.mul dF₂) (db₁.mul db₂) hb
    (fun s => by rw [hE₁, hE₂]; exact hC s)
    (by norm_num) (fun s => by ring) (fun _ _ => one_ne_zero)
    (fun s => by linear_combination (F₂ s * b₂ s) * f₁ s + (a₁ s * E₁ s * F₂ (1 - s)) * f₂ s)
    (fun s _ => by
      have h1 := g₁ s
      have h2 := g₂ s
      generalize Fintype.card (CP k) = n at h1 h2 ⊢
      linear_combination (a₂ s * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ n) * h1 +
        (c₁ * b₁ s * (Gammaℂ (s + 1 / 2))⁻¹ ^ n) * h2)
  refine ⟨hsupp, fun s => F₁ s * F₂ s, Λ, w, dF₁.mul dF₂, dΛ, hw, fun s hs => ?_,
    fun s hs => by rw [hpos s hs, ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.two_mul_card_complexPlaces₃], hfe⟩
  convert (p₁ s hs).mul (p₂ s hs) using 2 with v
  simp only [LocalLanglandsCorrespondence.parI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, parameterLFactorInv_add, mul_inv]
end ModularityOverCMFields.PairFunctionalEquation₂
namespace ModularityOverCMFields
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity PairFunctionalEquation₂
open AutomorphicTensorProduct (Isob cf satI)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.epsC : IsobaricFunctionalEquationConductor := by
  intro k _ _ A m hU hr hinf hp hm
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
    have e : ∀ v : TotallyRealModularity.Pl k, LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) {cf π two_pos} = Cusp.par (ptV k v) π := fun v => by
      simp [LocalLanglandsCorrespondence.parI]
    obtain ⟨h0, L, Λ, w, h1, h2, h4, h5, h6, h7⟩ := (BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.cusp_functional_equation_finprod hGA1) π hu hcc hi m (fun v => by
      obtain ⟨c, hc⟩ := hm v
      exact ⟨c, fun s => by rw [← e]; exact hc s⟩)
    exact ⟨h0, L, Λ, w, h1, h2, h4, fun s hs => by simpa only [e] using h5 s hs, h6, h7⟩
  · exact (BundledImplications.L.BundledPotentialModularity.PairFunctionalEquation₂.pair_functional_equation_finprod hGA1) χ₁ χ₂ hU hinf hp m hm
end ModularityOverCMFields
end
end
