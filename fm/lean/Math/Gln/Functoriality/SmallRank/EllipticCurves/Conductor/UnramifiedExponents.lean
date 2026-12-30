import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.MultiplicativeLocalFactor
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open SymmetricPowerDeduction.Loc
noncomputable section
namespace TotallyRealModularity.UnramifiedEpsilonExponents
variable (x : Pt)
abbrev nn : ℤ := nPsi x (psi x)
theorem q_ne : (x.q : ℂ) ≠ 0 := by
  have := (LocalCoefficients.wlf.weil.phi x).2.2.1
  exact_mod_cast (by omega : x.q ≠ 0)
theorem isCh_unramified_mul_norm {a : BoundedIrreducibleWeilCharacter x.k x.P} (ha : IsUnramifiedIrreducible a) (s : ℂ) : IsCh x.k x.P 1 (a.1 * nrm x.k x.P s) :=
  ((isWeilCharacter_iff.1 ha.isB.isWeilCharacter₂).tw LocalCoefficients.wlf.weil (z := s) False.elim).isWeilCharacter₂
def pi0 : x.Kˣ := Classical.epsilon fun π : x.Kˣ => x.Unif π
theorem pi0_unif : x.Unif (pi0 x : x.K) := by
  have W := LocalCoefficients.wlf.weil
  exact Classical.epsilon_spec (p := fun π : x.Kˣ => x.Unif π) ⟨weilReciprocityMap x ⟨_, (W.phi x).1⟩, by
    rw [Pt.Unif, LocalCoefficients.wlf.rc.val, (W.phi x).2.1]⟩
theorem pi0_deg : ∃ w : x.W, weilReciprocityMap x w = pi0 x ∧ deg x.k x.P w = -1 := by
  obtain ⟨w, hw⟩ := LocalCoefficients.wlf.rc.surj x (pi0 x)
  refine ⟨w, hw, ?_⟩
  have h := LocalCoefficients.wlf.rc.val x w
  rw [hw, pi0_unif x] at h
  exact (WithZero.exp_injective h).symm
theorem cond_unr {a : BoundedIrreducibleWeilCharacter x.k x.P} (ha : IsUnramifiedIrreducible a) {s : ℂ} {χ : x.Kˣ →* ℂˣ} (h2 : a.1 * nrm x.k x.P s = chQ x χ) :
    cond x χ = 0 := Nat.sInf_eq_zero.2 (Or.inl fun u hu _ => by
  have W := LocalCoefficients.wlf.weil
  obtain ⟨w', rfl⟩ := LocalCoefficients.wlf.rc.surj x u
  rw [LocalCoefficients.wlf.rc.val, WithZero.exp_eq_one, ← mem_localInertiaGroup_iff_deg_eq_zero W w'.2] at hu
  have := congrFun h2 w'
  simp only [Pi.mul_apply, ha _ hu, nrm_I W x _ hu, chQ, subgroupExtendByZero_coe, mul_one] at this
  exact Units.ext this.symm)
theorem eps_unr {a : BoundedIrreducibleWeilCharacter x.k x.P} (ha : IsUnramifiedIrreducible a) : ∃ c : ℂ, ∀ s : ℂ,
    deligneEpsilon x (psi x) (sd x (psi x)) (a.1 * nrm x.k x.P s) = c * (x.q : ℂ) ^ (-((nn x : ℂ) * s)) := by
  have P := LocalCoefficients.wlf.psi
  have D := E.isEps ClassFieldsTheory.deligne41
  have g1 : GoodPsi x (psi x) := (P.std x).2
  obtain ⟨w, hw, dw⟩ := pi0_deg x
  refine ⟨(a.1 w * x.q) ^ nn x * (((sd x (psi x)).real x.O : ℝ) : ℂ), fun s => ?_⟩
  obtain ⟨χ, h1, h2⟩ := (LocalCoefficients.wlf.rc.ch1 x _).1 (isCh_unramified_mul_norm x ha s)
  have hc := cond_unr x ha h2
  have e : ((χ (pi0 x) : ℂˣ) : ℂ) = a.1 w * (x.q : ℂ) ^ (-s) := by
    have := congrFun h2 w
    rw [← hw]
    simp only [Pi.mul_apply, chQ, subgroupExtendByZero_coe, nrm, dw] at this
    rw [← this]
    congr 2
    push_cast
    ring
  have t : tate x χ (psi x) (sd x (psi x)) = ((χ (pi0 x) : ℂ) * x.q) ^ nn x * (((sd x (psi x)).real x.O : ℝ) : ℂ) := by
    rw [tate, if_pos hc]; rfl
  rw [h2, D.one x _ _ _ g1 (P.sd x _ g1).1 h1, t, e,
    show a.1 w * (x.q : ℂ) ^ (-s) * x.q = (a.1 w * x.q) * (x.q : ℂ) ^ (-s) by ring, mul_zpow,
    show -((nn x : ℂ) * s) = (nn x : ℂ) * (-s) by ring, Complex.cpow_int_mul]
  ring
theorem eps_par (φ : Multiset (IrrF x × ℝ)) (h : ∀ a ∈ φ, a.1.2 = 0 ∧ IsUnramifiedIrreducible a.1.1) : ∃ c : ℂ, ∀ s : ℂ,
    epsPsi x (psi x) φ s = c * (x.q : ℂ) ^ (-(((Multiset.card φ : ℂ) * (nn x : ℂ)) * s)) := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨1, fun s => ((congrArg Multiset.prod (Multiset.map_zero _)).trans Multiset.prod_zero).trans (by simp)⟩
  | cons e φ ih =>
    obtain ⟨c', hc'⟩ := ih fun a ha => h a (Multiset.mem_cons_of_mem ha)
    obtain ⟨⟨a, j⟩, r⟩ := e
    obtain ⟨rfl, ha⟩ : j = 0 ∧ IsUnramifiedIrreducible a := h _ (Multiset.mem_cons_self _ _)
    obtain ⟨c, hc⟩ := eps_unr x ha
    refine ⟨c * (x.q : ℂ) ^ (-((nn x : ℂ) * r)) * c', fun s => ?_⟩
    have e1 : epsPsi x (psi x) ((((a, 0), r) : IrrF x × ℝ) ::ₘ φ) s =
        indecomposableEpsilon x (psi x) (a, 0) (s + r) * epsPsi x (psi x) φ s :=
      (congrArg Multiset.prod (Multiset.map_cons _ _ _)).trans (Multiset.prod_cons _ _)
    have e2 : indecomposableEpsilon x (psi x) (a, 0) (s + r) = deligneEpsilon x (psi x) (sd x (psi x)) (a.1 * nrm x.k x.P (s + r)) := by
      simp [indecomposableEpsilon, seg]
    have e3 : -(((Multiset.card ((((a, 0), r) : IrrF x × ℝ) ::ₘ φ) : ℂ) * (nn x : ℂ)) * s) =
        -((nn x : ℂ) * s) + -(((Multiset.card φ : ℂ) * (nn x : ℂ)) * s) := by
      rw [Multiset.card_cons]; push_cast; ring
    refine e1.trans ?_
    rw [e2, hc, hc', e3, Complex.cpow_add _ _ (q_ne x),
      show -((nn x : ℂ) * (s + r)) = -((nn x : ℂ) * r) + -((nn x : ℂ) * s) by ring, Complex.cpow_add _ _ (q_ne x)]
    ring
theorem card_unr (φ : Par x) (h : Unr φ) : Multiset.card φ = parameterDim φ := by
  have : φ.map (fun a => (locOf x).dim a.1) = φ.map fun _ => 1 := Multiset.map_congr rfl fun a ha => by
    obtain ⟨h0, h1⟩ := h a ha
    show ⌊(a.1.1.1 1).re⌋₊ * (a.1.2 + 1) = 1
    rw [h0, h1 1 (one_mem _)]
    simp
  rw [parameterDim, this]
  simp
theorem epsilon_unramified_tensor_special {a : BoundedIrreducibleWeilCharacter x.k x.P} (ha : IsUnramifiedIrreducible a) : ∃ c : ℂ, ∀ s : ℂ,
    epsPsi x (psi x) {((a, 1), 0)} s = c * (x.q : ℂ) ^ (-((1 + 2 * (nn x : ℂ)) * s)) := by
  have P := LocalCoefficients.wlf.psi
  have D := E.isEps ClassFieldsTheory.deligne41
  have g1 : GoodPsi x (psi x) := (P.std x).2
  obtain ⟨c, hc⟩ := eps_unr x ha
  refine ⟨c * c * (-(a.1 (Phi x.k x.P))) * (x.q : ℂ) ^ ((1 : ℂ) / 2), fun s => ?_⟩
  have e0 : epsPsi x (psi x) {((a, 1), 0)} s = indecomposableEpsilon x (psi x) (a, 1) (s + ((0 : ℝ) : ℂ)) :=
    (congrArg Multiset.prod (Multiset.map_singleton _ _)).trans (Multiset.prod_singleton _)
  rw [Complex.ofReal_zero, add_zero] at e0
  have e1 : seg x 1 s = nrm x.k x.P (s + 1 / 2) + nrm x.k x.P (s - 1 / 2) := by
    simp only [seg, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    congr 2 <;> push_cast <;> ring
  have e2 : deligneEpsilon x (psi x) (sd x (psi x)) (a.1 * seg x 1 s) =
      deligneEpsilon x (psi x) (sd x (psi x)) (a.1 * nrm x.k x.P (s + 1 / 2)) *
        deligneEpsilon x (psi x) (sd x (psi x)) (a.1 * nrm x.k x.P (s - 1 / 2)) := by
    rw [e1, mul_add]
    exact D.add x _ _ 1 1 _ _ g1 (P.sd x _ g1).1 (isCh_unramified_mul_norm x ha _) (isCh_unramified_mul_norm x ha _)
  have e3 : indecomposableEpsilon x (psi x) (a, 1) s = deligneEpsilon x (psi x) (sd x (psi x)) (a.1 * seg x 1 s) *
      -(a.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s - 1 / 2))) := by
    simp only [indecomposableEpsilon, if_pos ha, Finset.prod_range_one]
    congr 4
    push_cast
    ring
  have e4 : -((1 + 2 * (nn x : ℂ)) * s) + (1 : ℂ) / 2 =
      -((nn x : ℂ) * (s + 1 / 2)) + -((nn x : ℂ) * (s - 1 / 2)) + -(s - 1 / 2) := by ring
  have e5 : (x.q : ℂ) ^ (-((1 + 2 * (nn x : ℂ)) * s)) * (x.q : ℂ) ^ ((1 : ℂ) / 2) =
      (x.q : ℂ) ^ (-((nn x : ℂ) * (s + 1 / 2))) * (x.q : ℂ) ^ (-((nn x : ℂ) * (s - 1 / 2))) *
        (x.q : ℂ) ^ (-(s - 1 / 2)) := by
    rw [← Complex.cpow_add _ _ (q_ne x), e4, Complex.cpow_add _ _ (q_ne x), Complex.cpow_add _ _ (q_ne x)]
  rw [e0, e3, e2, hc, hc]
  linear_combination (-(c * c * a.1 (Phi x.k x.P))) * (-e5)
theorem cast2 {n : ℕ} (h : n = 2) (z : ℤ) (s : ℂ) : -((n : ℂ) * (z : ℂ) * s) = -(((2 * (z : ℝ) : ℝ) : ℂ) * s) := by
  subst h; push_cast; ring
theorem neg_one_add_two_mul_intCast_ofReal (z : ℤ) (s : ℂ) : -((1 + 2 * (z : ℂ)) * s) = -(((1 + 2 * (z : ℝ) : ℝ) : ℂ) * s) := by
  push_cast; ring
end TotallyRealModularity.UnramifiedEpsilonExponents
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (ptV)
noncomputable section
namespace TotallyRealModularity
open EllipticTateModule FrobeniusRootsBaseChange WeilDeligneTheory SymmetricPowerDeduction.Loc
theorem UnramifiedEpsilonExponents.good (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (v : Pl k) (h : (π.loc v).Sph) :
    HasEpsilonExponent₂ π v (2 * nP v) := by
  have O := LocalCoefficients.Det.parOps S 2 (ptV k v) π
  have u : Unr (Cusp.par (ptV k v) π) := O.2.2.2.2.2.1.1 h
  have d : Multiset.card (Cusp.par (ptV k v) π) = 2 := (UnramifiedEpsilonExponents.card_unr _ _ u).trans O.2.2.2.2.1
  obtain ⟨c, hc⟩ := UnramifiedEpsilonExponents.eps_par (ptV k v) (Cusp.par (ptV k v) π) u
  exact ⟨c, fun s => (hc s).trans (congrArg (fun t => c * ((ptV k v).q : ℂ) ^ t) (UnramifiedEpsilonExponents.cast2 d _ s))⟩
theorem UnramifiedEpsilonExponents.mult (H : Hy) (hPM : T.PointMapAdditive) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
    (π : Cusp k (Fin 2)) (hw : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) (v : Pl k)
    (hm : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k)) : HasEpsilonExponent₂ π v (1 + 2 * nP v) := by
  have ev : pl k (ptV k v).P (ptV k v).max = v := place_ptV v
  obtain ⟨δ, hh, hN, -, hmu, hmain⟩ := H.mz k W (ptV k v).P (ptV k v).max
    (by rw [ev]; exact fun hj => UnramifiedQuadraticLocalFactors.not_mult W v hj hm)
  obtain ⟨ax, φ1, -, axδ⟩ := par_form H hPM W π hw hM v hh hN hmain
  have hu : IsUnramifiedIrreducible ax := fun g hg => by
    rw [axδ g ((LocalCoefficients.wlf.weil.le (ptV k v)).1 hg), (FrobeniusRootsBaseChange.tr_mul W ev hmu).1 hm g hg]
    simp
  obtain ⟨c, hc⟩ := UnramifiedEpsilonExponents.epsilon_unramified_tensor_special (ptV k v) hu
  exact ⟨c, fun s => (congrArg (fun φ => epsPsi (ptV k v) (psi (ptV k v)) φ s) φ1).trans
    ((hc s).trans (congrArg (fun t => c * ((ptV k v).q : ℂ) ^ t) (UnramifiedEpsilonExponents.neg_one_add_two_mul_intCast_ofReal _ s)))⟩
theorem epsilonExponentSemistable_of_tateModuleGoodReduction (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ru : RamanujanSelberg.UnramifiedParameterRestriction₂) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower)
    (mz : TateModuleNonIntegralJ) (st : SteinbergIwahoriEigenvector) (bg : MoretBaillyTheory.T.BigImageChebotarev) (od : OddOrderPrimesChebotarev) (tx : T.TateModuleExistence) (tg : T.TateModuleGoodReduction) (br : T.MinimalModelComparison) : EpsilonExponentSemistable :=
  fun _ _ _ W _ π ⟨hw, _, hM⟩ v => ⟨fun h => UnramifiedEpsilonExponents.good S π v (hM v h).1,
    UnramifiedEpsilonExponents.mult ⟨mf, C, S, sm, ru, pu, fa, mz, st, bg, od, tx, tg, br, WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂,
      EllipticTateModule.fullImagePersists_of tx EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.ine EllipticTateModule.dck EllipticTateModule.adequate₂, EllipticTateModule.du', EllipticTateModule.L.goodReductionBasics₂, EllipticTateModule.sel EllipticTateModule.L.cheb, EllipticTateModule.ine, EllipticTateModule.L.cheb⟩ EllipticTateModule.L.pm W π hw hM v⟩
end TotallyRealModularity
end
end
