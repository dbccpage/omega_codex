import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.MultiplicativeLocalFactor
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.TateModuleLine
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealModularity.PotentiallyMultiplicativeExponent
open ClassFieldsTheory.H
variable {x : Pt}

theorem tr_step {χ : x.Kˣ →* ℂˣ} (h2 : ∀ a, χ a ^ 2 = 1) (t : Valued.v (2 : x.K) = 1) {m : ℕ} (hm : 1 ≤ m)
    (h : Tr χ ((m : ℤ) + 1)) : Tr χ (m : ℤ) := by
  intro u hu hv
  have t0 : (2 : x.K) ≠ 0 := fun e => by rw [e, map_zero] at t; exact zero_ne_one t
  obtain ⟨z, hzd⟩ : ∃ z : x.K, (u : x.K) = 1 + 2 * z := ⟨((u : x.K) - 1) / 2, by field_simp; ring⟩
  have hz : Valued.v z ≤ exp (-(m : ℤ)) := by
    have : Valued.v ((u : x.K) - 1) = Valued.v z := by
      rw [hzd, add_sub_cancel_left, map_mul, t, one_mul]
    rwa [this] at hv
  have lt1 : (exp (-(m : ℤ)) : ℤᵐ⁰) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.2 (by omega)
  obtain ⟨w, wz, w1⟩ := ex_unit (hz.trans_lt lt1)
  have w0 : (w : x.K) ≠ 0 := w.ne_zero
  have e1 : χ u = χ (u * (w ^ 2)⁻¹) * χ w ^ 2 := by
    rw [map_mul, map_inv, map_pow, inv_mul_cancel_right]
  rw [e1, h2, mul_one]
  refine h _ ?_ ?_
  · simp [hu, w1]
  · have e2 : ((u * (w ^ 2)⁻¹ : x.Kˣ) : x.K) - 1 = -(z ^ 2) / (w : x.K) ^ 2 := by
      push_cast
      rw [hzd, wz] at *
      field_simp
      ring
    rw [e2, map_div₀, Valuation.map_neg, map_pow, map_pow, w1, one_pow, div_one, pow_two]
    calc Valued.v z * Valued.v z ≤ exp (-(m : ℤ)) * exp (-(m : ℤ)) := mul_le_mul' hz hz
      _ = exp (-(m : ℤ) + -(m : ℤ)) := (exp_add _ _).symm
      _ ≤ exp (-((m : ℤ) + 1)) := exp_le_exp.2 (by omega)

theorem tr_one {χ : x.Kˣ →* ℂˣ} (h2 : ∀ a, χ a ^ 2 = 1) (t : Valued.v (2 : x.K) = 1) (n : ℕ)
    (h : Tr χ ((1 + n : ℕ) : ℤ)) : Tr χ ((1 : ℕ) : ℤ) := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (tr_step h2 t (by omega) (by simpa [add_assoc] using h))

theorem cond_one {χ : x.Kˣ →* ℂˣ} (hχ : Continuous χ) (h2 : ∀ a, χ a ^ 2 = 1) (t : Valued.v (2 : x.K) = 1)
    (h0 : cond x χ ≠ 0) : cond x χ = 1 :=
  le_antisymm (cond_le (tr_one h2 t (cond x χ) ((tr_cond hχ).mono (by omega)))) (by omega)

theorem two_v {k : Fld} [NumberField k] {v : HeightOneSpectrum (𝓞 k)} (h : (2 : 𝓞 k) ∉ v.asIdeal) :
    Valued.v (2 : v.adicCompletion k) = 1 := by
  have e : (2 : v.adicCompletion k) = algebraMap k (v.adicCompletion k) (algebraMap (𝓞 k) k 2) := by
    rw [map_ofNat, map_ofNat]
  rw [e, val_alg, v.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_eq_one_iff.2 h

theorem cq (s : ℂ) (m : ℤ) : (((x.q : ℝ) ^ m : ℝ) : ℂ) ^ s = (x.q : ℂ) ^ (m * s) := by
  rw [← Real.rpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
    Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]

theorem epsilon_ramified_tensor_special (ax : BoundedIrreducibleWeilCharacter x.k x.P) (ax1 : ax.1 1 = 1) (hr : ¬ IsUnramifiedIrreducible ax) (h2 : ∀ g ∈ x.W, ax.1 g ^ 2 = 1)
    (t : Valued.v (2 : x.K) = 1) {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) :
    ∃ c : ℂ, ∀ s, epsPsi x ψ ({((ax, 1), 0)} : Par x) s =
      c * (x.q : ℂ) ^ (-(((2 + 2 * (nPsi x ψ : ℝ) : ℝ) : ℂ) * s)) := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have R := LocalCoefficients.Loc.WeilGroupRankOne.rc
  obtain ⟨n, ρ, sm, -, -, e⟩ := ax.2
  have n1 : n = 1 := by
    have h1 := ax1
    rw [e, ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)] at h1
    change Matrix.trace (ρ 1) = 1 at h1
    rw [map_one, Matrix.trace_one] at h1
    simpa using h1
  subst n1
  obtain ⟨μ, hμ, eμ⟩ := (R.ch1 x ax.1).1 ⟨ρ, sm, e⟩
  have k : ∀ w : x.W, ax.1 w = μ (weilReciprocityMap x w) := fun w => by
    rw [eμ, chQ, subgroupExtendByZero_of_mem₂ _ w.2]
  have sq : ∀ a, μ a ^ 2 = 1 := fun a => by
    obtain ⟨w, rfl⟩ := R.surj x a
    ext
    have := h2 _ w.2
    rw [k] at this
    simpa using this
  have c0 : cond x μ ≠ 0 := fun c => hr fun g hg => by
    have hw := (W.le x).1 hg
    have := k ⟨g, hw⟩
    rw [this, (cond_zero hμ).1 c _ (mem_completionUnits_iff_ord.2 (by
      rw [LocalCoefficients.Loc.od_recL_eq_neg_deg, (W.ker x g hw).1.2 hg]; rfl))]
    simp
  have c1 := cond_one hμ sq t c0
  have I := E.isEps ClassFieldsTheory.deligne41
  have sdh := (LocalCoefficients.Loc.WeilGroupRankOne.psi.sd x ψ g).1
  refine ⟨tate x μ ψ (sd x ψ) ^ 2, fun s => ?_⟩
  have key : ax.1 * seg x 1 s = chQ x (μ * E.om x (s + 1 / 2)) + chQ x (μ * E.om x (s - 1 / 2)) := by
    rw [E.character_mul_normQuasicharacter R, E.character_mul_normQuasicharacter R, ← eμ, ← mul_add]
    congr 1
    simp only [seg, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    congr 2 <;> push_cast <;> ring
  have ic : ∀ z, IsCh x.k x.P 1 (chQ x (μ * E.om x z)) := fun z => (R.ch1 x _).2 ⟨_, hμ.mul (E.continuous_normQuasicharacter z), rfl⟩
  have hz : ∀ z, deligneEpsilon x ψ (sd x ψ) (chQ x (μ * E.om x z)) =
      tate x μ ψ (sd x ψ) * (x.q : ℂ) ^ (((-(1 + nPsi x ψ) : ℤ) : ℂ) * z) := fun z => by
    rw [I.one x ψ _ _ g sdh (hμ.mul (E.continuous_normQuasicharacter z)), E.tate_mul_normQuasicharacter, cq, c1]
    norm_num
  have q0 : (x.q : ℂ) ≠ 0 := q_ne x
  show (Multiset.map _ _).prod = _
  rw [Multiset.map_singleton, Multiset.prod_singleton]
  show indecomposableEpsilon x ψ (ax, 1) (s + ((0 : ℝ) : ℂ)) = _
  rw [indecomposableEpsilon, if_neg hr, mul_one, Complex.ofReal_zero, add_zero]
  show deligneEpsilon x ψ (sd x ψ) (ax.1 * seg x 1 s) = _
  rw [key, I.add x ψ _ 1 1 _ _ g sdh (ic _) (ic _), hz, hz, mul_mul_mul_comm, ← Complex.cpow_add _ _ q0, ← pow_two]
  congr 2
  push_cast
  ring
end TotallyRealModularity.PotentiallyMultiplicativeExponent
end
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace TotallyRealModularity
open EllipticTateModule FrobeniusRootsBaseChange WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp)
namespace PotentiallyMultiplicativeExponent
theorem unr_δ {x : Pt} {ax : BoundedIrreducibleWeilCharacter x.k x.P} {δ : G → ℤˣ} (axδ : ∀ g ∈ x.W, ax.1 g = ((δ g : ℤ) : ℂ)) (u : IsUnramifiedIrreducible ax) :
    ∀ g ∈ Ine x.P ⊓ Gal x.k, δ g = 1 := fun g hg => by
  have h1 := u g hg
  rw [axδ g ((LocalCoefficients.wlf.weil.le x).1 hg)] at h1
  rcases Int.units_eq_one_or (δ g) with h | h
  · exact h
  · rw [h] at h1; norm_num at h1
theorem sq_δ {x : Pt} {ax : BoundedIrreducibleWeilCharacter x.k x.P} {δ : G → ℤˣ} (axδ : ∀ g ∈ x.W, ax.1 g = ((δ g : ℤ) : ℂ)) :
    ∀ g ∈ x.W, ax.1 g ^ 2 = 1 := fun g hg => by
  rw [axδ g hg]
  rcases Int.units_eq_one_or (δ g) with h | h <;> rw [h] <;> simp
end PotentiallyMultiplicativeExponent
theorem PotentiallyMultiplicativeExponent.par_dat (H : Hy) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
    (π : Cusp k (Fin 2)) (hw : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) (v : Pl k)
    (hj : ¬ IsJIntegralAt₂ W v) (ha : (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers k)) :
    ∃ ax : BoundedIrreducibleWeilCharacter k (ptV k v).P, Cusp.par (ptV k v) π = {((ax, 1), 0)} ∧ ax.1 1 = 1 ∧ ¬ IsUnramifiedIrreducible ax ∧
      ∀ g ∈ (ptV k v).W, ax.1 g ^ 2 = 1 := by
  have ev : pl k (ptV k v).P (ptV k v).max = v := place_ptV v
  obtain ⟨δ, hh, hN, -, hmu, hmain⟩ := H.mz k W (ptV k v).P (ptV k v).max (by rwa [ev])
  have hmu' := FrobeniusRootsBaseChange.tr_mul W ev hmu
  obtain ⟨ax, φ1, ax1, axδ⟩ := par_form H EllipticTateModule.L.pm W π hw hM v hh hN hmain
  exact ⟨ax, φ1, ax1, fun u => ha.additiveReduction.ne
    (hmu'.2 (PotentiallyMultiplicativeExponent.unr_δ (x := ptV k v) axδ u)).multiplicativeReduction, PotentiallyMultiplicativeExponent.sq_δ (x := ptV k v) axδ⟩
theorem PotentiallyMultiplicativeExponent.t2 {k : Fld} [NumberField k] {v : Pl k} (h2 : (2 : 𝓞 k) ∉ v.asIdeal) : Valued.v (2 : (ptV k v).K) = 1 :=
  PotentiallyMultiplicativeExponent.two_v h2
theorem PotentiallyMultiplicativeExponent.epsilon_place_ramified_special {k : Fld} [NumberField k] {v : Pl k} (ax : BoundedIrreducibleWeilCharacter k (ptV k v).P) (ax1 : ax.1 1 = 1) (hr : ¬ IsUnramifiedIrreducible ax)
    (sq2 : ∀ g ∈ (ptV k v).W, ax.1 g ^ 2 = 1) (t : Valued.v (2 : (ptV k v).K) = 1) {φ : Par (ptV k v)}
    (φ1 : φ = {((ax, 1), 0)}) : ∃ c : ℂ, ∀ s, epsPsi (ptV k v) (psi (ptV k v)) φ s =
      c * ((ptV k v).q : ℂ) ^ (-(((2 + 2 * (nP v : ℝ) : ℝ) : ℂ) * s)) := by
  subst φ1
  exact PotentiallyMultiplicativeExponent.epsilon_ramified_tensor_special (x := ptV k v) ax ax1 hr sq2 t (ψ := psi (ptV k v)) (WeilDeligneTheory.psi'.std (ptV k v)).2
theorem PotentiallyMultiplicativeExponent.exp_of (H : Hy) : EpsilonExponentPotMultiplicative := fun k _ _ W _ π hm v hj ha h2 => by
  obtain ⟨ax, φ1, ax1, hr, sq2⟩ := PotentiallyMultiplicativeExponent.par_dat H W π hm.1 hm.2.2 v hj ha
  exact PotentiallyMultiplicativeExponent.epsilon_place_ramified_special ax ax1 hr sq2 (PotentiallyMultiplicativeExponent.t2 h2) φ1
theorem epsilonExponentPotMultiplicative_of (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ru : RamanujanSelberg.UnramifiedParameterRestriction₂) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower)
    (st : SteinbergIwahoriEigenvector) (bg : MoretBaillyTheory.T.BigImageChebotarev) (od : OddOrderPrimesChebotarev) (tx : EllipticTateModule.T.TateModuleExistence) (tg : EllipticTateModule.T.TateModuleGoodReduction) (br : EllipticTateModule.T.MinimalModelComparison) : EpsilonExponentPotMultiplicative :=
  PotentiallyMultiplicativeExponent.exp_of ⟨mf, C, S, sm, ru, pu, fa, mulZ, st, bg, od, tx, tg, br, WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂,
    EllipticTateModule.fullImagePersists_of tx EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.ine EllipticTateModule.dck EllipticTateModule.adequate₂, EllipticTateModule.du', EllipticTateModule.L.goodReductionBasics₂, EllipticTateModule.sel EllipticTateModule.L.cheb, EllipticTateModule.ine, EllipticTateModule.L.cheb⟩
end TotallyRealModularity
