import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.ConductorStatements
import Gln.Functoriality.SmallRank.LFunctions.EllipticCurvesOverCMFields.MultiplicativeLocalFactor
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeilCM.Main
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.UnramifiedExponents
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.PotentiallyMultiplicative
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeilCM.InertiaInvariants
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.NonintegralJInvariant
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.PotentiallyGood
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.MultiplicativeLocalFactor
import Gln.Functoriality.SmallRank.LFunctions.EllipticCurvesOverCMFields.ComplexGammaFactor
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.Discriminant
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LocalParameter
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.PairFunctionalEquation₂
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc ModularityOverCMFields.NonintegralJLocalFactor
open PolarisedDeformation (pt)
open TotallyRealModularity (pl)
open AutomorphicTensorProduct (Isob cf satI)
theorem fin_par (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hA : ModularityOverCMFields.Z.LocalParameterDetOne₂) (mz : TotallyRealModularity.TateModuleNonIntegralJ) (K : Fld) [NumberField K] [IsCMField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (_ : HasUniformlyBigImage K (W.map (algebraMap K Qb))) (π : Cusp K (Fin 2)) (w0 : W0 π) (P : Ideal Zb)
    (hP : P.IsMaximal) (δ : G → ℤˣ) (hj : ¬ TotallyRealModularity.IsJIntegralAt₂ W (pl K P hP)) (tri : Zz.Tri K (W.map (algebraMap K Qb)) P δ)
    (hz : ∀ g d a, ModularityOverCMFields.Z.ActsAsFrobeniusPow₂ K P g d → 0 < d → ModularityOverCMFields.Z.Eig π P hP g a →
      a = (δ g : ℂ) * (√(GaloisComparison.qq K P) : ℝ) ^ d ∨ a = (δ g : ℂ) / (√(GaloisComparison.qq K P) : ℝ) ^ d) :
    ∃ (b : BoundedIrreducibleWeilCharacter (pt K P hP).k (pt K P hP).P) (δ' : G → ℤˣ), Cusp.par (pt K P hP) π = {((b, 1), 0)} ∧ b.1 1 = 1 ∧
      (∀ g ∈ (pt K P hP).W, b.1 g = ((δ' g : ℤ) : ℂ)) ∧
      ((TotallyRealModularity.minEq W (pl K P hP)).HasMultiplicativeReduction ((pl K P hP).adicCompletionIntegers K) ↔
        ∀ g ∈ Ine P ⊓ Gal K, δ' g = 1) := by
  have Wl := LocalCoefficients.wlf.weil
  set x := PolarisedDeformation.pt K P hP with hx
  have tE : ModularityOverCMFields.Z.tr π P hP = WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.Cusp.par x π) := by
    show WeilDeligneTheory.chP _ (LocalLanglandsCorrespondence.parI _ _) = _
    rw [show LocalLanglandsCorrespondence.parI x {AutomorphicTensorProduct.cf π two_pos} = AutomorphicRepresentationsGL.Cusp.par x π from Multiset.singleton_bind _ _]
  obtain ⟨hE, -, hD, -⟩ := (hA K π w0.2.2).1 P hP
  have hq : 1 < x.q := (Wl.phi x).2.2.1
  have Q0 : (0 : ℝ) < x.q := by exact_mod_cast (by omega : 0 < x.q)
  have r0 : ((√(x.q : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Q0).ne'
  have rq : ((√(x.q : ℝ) : ℝ) : ℂ) ^ 2 = (x.q : ℂ) := by
    exact_mod_cast Real.sq_sqrt Q0.le
  have fr : ∀ φ, IsFrob K P φ → φ ∈ x.W ∧ deg x.k x.P φ = 1 ∧ ∃ a : ℂ, a ≠ 0 ∧
      (∀ n : ℤ, chP x (Cusp.par x π) (φ ^ n) = a ^ n + a⁻¹ ^ n) ∧
      a + a⁻¹ = ((δ φ : ℤ) : ℂ) * (((√(x.q : ℝ) : ℝ) : ℂ) + ((√(x.q : ℝ) : ℝ) : ℂ)⁻¹) ∧
      (a ^ 2 = (x.q : ℂ) ^ 1 ∨ a⁻¹ ^ 2 = (x.q : ℂ) ^ 1) := fun φ hφ => by
    have m : φ ∈ x.W := mem_weilGroup_of_isFrob hφ
    have d1 : deg x.k x.P φ = 1 := ((Wl.ker x φ m).2).2 hφ
    have h1 : ModularityOverCMFields.Z.ActsAsFrobeniusPow₂ K P φ 1 := by simpa using ModularityOverCMFields.PositiveDegreeEigenvalues.frobeniusDegree_pow hφ 1
    obtain ⟨a, he⟩ := hE φ (hD _ _ h1)
    have ha := hz φ 1 a h1 one_pos he
    simp only [pow_one] at ha
    obtain ⟨v1, v2⟩ := eig_val (r := ((√(x.q : ℝ) : ℝ) : ℂ)) (unit_sq (δ φ)) ha
    rw [rq] at v2
    exact ⟨m, d1, a, he.1, fun n => by rw [← tE]; exact he.2 n, v1, by simpa using v2⟩
  obtain ⟨φ₀, hφ₀⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob x
  obtain ⟨m₀, d₀, a₀, -, t₀, -, y₀⟩ := fr φ₀ hφ₀
  have dim := (LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1
  obtain ⟨b, t, φ1, b1⟩ := shape_of dim (ModularityOverCMFields.ExponentGrowthBound.small_x S hs x π w0.1) m₀ one_pos (by simpa using d₀) t₀ y₀
  have val : ∀ φ, IsFrob K P φ → b.1 φ * (x.q : ℂ) ^ (t : ℂ) = ((δ φ : ℤ) : ℂ) := fun φ hφ => by
    obtain ⟨-, d1, a, -, e, v, -⟩ := fr φ hφ
    refine st_val b d1 hq ?_
    have e1 := e 1
    simp only [zpow_one] at e1
    rw [← v, ← e1, φ1]
    exact (congrFun (TotallyRealModularity.FrobeniusRootsBaseChange.chP_singleton_eq_mul_seg x b 1 t) _).symm
  have t0 : t = 0 := t_zero hq (norm_b b b1 m₀) (by
    rcases Int.units_eq_one_or (δ φ₀) with h | h <;> simp [h]) (val φ₀ hφ₀)
  subst t0
  obtain ⟨δ', hh, hN, hsp, hmu, hmain⟩ := mz K W P hP hj
  obtain ⟨l, lp, lP⟩ : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P := by
    by_cases h : ((2 : ℕ) : Zb) ∈ P
    · refine ⟨3, Nat.prime_three, fun h' => ?_⟩
      have := CharactersWithLocalConditions.prime_unique hP.ne_top Nat.prime_two Nat.prime_three h h'
      omega
    · exact ⟨2, Nat.prime_two, h⟩
  have : Fact l.Prime := ⟨lp⟩
  have o : EllipticTateModule.IsEllipticCurveOver K (W.map (algebraMap K Qb)) := ⟨inferInstance, (W.a₁).2, (W.a₂).2, (W.a₃).2, (W.a₄).2, (W.a₆).2, by
    rw [WeierstrassCurve.map_Δ]
    exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero⟩
  obtain ⟨⟨e, ρ, tt⟩, -⟩ := (EllipticTateModule.L.existenceProperty K _ o).2.2.2.2 l
  obtain ⟨X, hX⟩ := tri l e ρ lP tt
  obtain ⟨⟨Y, hY⟩, -⟩ := hmain l e ρ lP tt
  have same : ∀ φ, IsFrob K P φ → δ φ = δ' φ := fun φ hφ => by
    have gl : φ ∈ loc K P := (Wl.le x).2 (mem_weilGroup_of_isFrob hφ)
    obtain ⟨-, x0, x1⟩ := hX φ gl
    obtain ⟨-, y0, y1⟩ := hY φ gl
    exact diag_eq_of_two_triangular_forms X Y (ρ φ) x0 x1 y0 y1 (TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hP lP hφ)
  have hm := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 b b1
  have inD : ∀ u ∈ x.W, u ∈ loc K P := fun u hu => (Wl.le x).2 hu
  have one : δ' 1 = 1 := by
    have := hh 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have axδ : ∀ g ∈ x.W, b.1 g = ((δ' g : ℤ) : ℂ) := fun g hg => by
    induction hg using Subgroup.closure_induction with
    | mem φ hφ =>
      have := val φ hφ
      rw [Complex.ofReal_zero, Complex.cpow_zero, mul_one, same φ hφ] at this
      exact this
    | one => simp [one, b1]
    | mul u w hu hw iu iw => rw [hm _ hu _ hw, iu, iw, hh _ (inD _ hu) _ (inD _ hw)]; simp
    | inv u hu iu =>
      have h1 := hh _ (inD _ hu) _ (inv_mem (inD _ hu))
      have h2 := hm _ hu _ (inv_mem hu)
      rw [mul_inv_cancel, one] at h1
      rw [mul_inv_cancel, b1, iu] at h2
      have h3 : δ' u⁻¹ = δ' u := by
        rcases Int.units_eq_one_or (δ' u) with h | h <;> rcases Int.units_eq_one_or (δ' u⁻¹) with h' | h' <;>
          rw [h, h'] at h1 ⊢ <;> simp at h1
      have h4 : ((δ' u : ℤ) : ℂ) * ((δ' u : ℤ) : ℂ) = 1 := by
        have := unit_sq (δ' u)
        rwa [sq] at this
      have c0 : ((δ' u : ℤ) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one h4
      rw [h3]
      exact mul_left_cancel₀ c0 (by rw [h4]; exact h2.symm)
  exact ⟨b, δ', φ1, b1, axδ, hmu⟩

variable {k : Fld} [NumberField k]
def HasEpsilonExponent (t : ℝ) (x : Pt) (π : Cusp x.k (Fin 2)) : Prop := ∃ c : ℂ, ∀ s, epsPsi x (psi x) (Cusp.par x π) s =
  c * (x.q : ℂ) ^ (-(((t + 2 * (nPsi x (psi x) : ℝ) : ℝ) : ℂ) * s))
theorem hasEpsilonExponent_mk_congr (fd : FiniteDimensional ℚ k) {v₁ v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (e : v₁ = v₂) (P : Ideal Zb)
    (m : P.IsMaximal) (o₁ o₂) (π : Cusp k (Fin 2)) (t : ℝ) (h : HasEpsilonExponent t (WeilDeligneTheory.Pt.mk k fd v₁ P m o₁) π) :
    HasEpsilonExponent t (WeilDeligneTheory.Pt.mk k fd v₂ P m o₂) π := by
  subst e; exact h
theorem hasEpsilonExponent_of_underlyingPrime (v : TotallyRealModularity.Pl k) (π : Cusp k (Fin 2)) (t : ℝ) (h : HasEpsilonExponent t (pt k (ptV k v).P (ptV k v).max) π) :
    HasEpsilonExponent t (ptV k v) π :=
  hasEpsilonExponent_mk_congr _ (ModularityOverCMFields.LocalParameterMatching.pl_ptV_eq_self v) _ _ _ _ π t h
theorem hasIsobaricEpsilonExponent_of_cuspidal {v : TotallyRealModularity.Pl k} {π : Cusp k (Fin 2)} {t : ℝ} (h : HasEpsilonExponent t (ptV k v) π) :
    HasIsobaricEpsilonExponent {cf π two_pos} v (t + 2 * TotallyRealModularity.nP v) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun s => (congrArg (fun φ => epsPsi (ptV k v) (psi (ptV k v)) φ s)
    (show LocalLanglandsCorrespondence.parI (ptV k v) {cf π two_pos} = Cusp.par (ptV k v) π from Multiset.singleton_bind _ _)).trans (hc s)⟩
theorem epsilonExponent_one_of_unramified_twist {x : Pt} (π : Cusp x.k (Fin 2)) (b : BoundedIrreducibleWeilCharacter x.k x.P) (δ' : G → ℤˣ) (φ1 : Cusp.par x π = {((b, 1), 0)})
    (axδ : ∀ g ∈ x.W, b.1 g = ((δ' g : ℤ) : ℂ)) (h : ∀ g ∈ Ine x.P ⊓ Gal x.k, δ' g = 1) : HasEpsilonExponent 1 x π := by
  have hu : IsUnramifiedIrreducible b := fun g hg => by
    rw [axδ g ((LocalCoefficients.wlf.weil.le x).1 hg), h g hg]
    simp
  obtain ⟨c, hc⟩ := TotallyRealModularity.UnramifiedEpsilonExponents.epsilon_unramified_tensor_special x hu
  exact ⟨c, fun s => (congrArg (fun φ => epsPsi x (psi x) φ s) φ1).trans
    ((hc s).trans (congrArg (fun t => c * (x.q : ℂ) ^ t) (TotallyRealModularity.UnramifiedEpsilonExponents.neg_one_add_two_mul_intCast_ofReal _ s)))⟩
theorem epsilonExponent_two_of_ramified_twist {x : Pt} (π : Cusp x.k (Fin 2)) (b : BoundedIrreducibleWeilCharacter x.k x.P) (δ' : G → ℤˣ) (φ1 : Cusp.par x π = {((b, 1), 0)})
    (b1 : b.1 1 = 1) (axδ : ∀ g ∈ x.W, b.1 g = ((δ' g : ℤ) : ℂ)) (h : ¬ ∀ g ∈ Ine x.P ⊓ Gal x.k, δ' g = 1)
    (t : Valued.v (2 : x.K) = 1) : HasEpsilonExponent 2 x π := by
  have hr : ¬ IsUnramifiedIrreducible b := fun u => h (TotallyRealModularity.PotentiallyMultiplicativeExponent.unr_δ (x := x) axδ u)
  obtain ⟨c, hc⟩ := TotallyRealModularity.PotentiallyMultiplicativeExponent.epsilon_ramified_tensor_special (x := x) b b1 hr (TotallyRealModularity.PotentiallyMultiplicativeExponent.sq_δ (x := x) axδ) t (ψ := psi x) (WeilDeligneTheory.psi'.std x).2
  exact ⟨c, fun s => (congrArg (fun φ => epsPsi x (psi x) φ s) φ1).trans (hc s)⟩
theorem exists_multiplicativeReduction_data (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hA : ModularityOverCMFields.Z.LocalParameterDetOne₂) (bc : BigImageTrichotomyCM) (mz : TotallyRealModularity.TateModuleNonIntegralJ) (na : Zz.NotAbZ) (ze : Zz.ZEm)
    [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (A : Isob k) (hM : IsIsobaricModular k W A) (v : TotallyRealModularity.Pl k) (hj : ¬ TotallyRealModularity.IsJIntegralAt₂ W v) :
    ∃ π : Cusp k (Fin 2), A = {cf π two_pos} ∧
    ∃ (b : BoundedIrreducibleWeilCharacter (pt k (ptV k v).P (ptV k v).max).k (pt k (ptV k v).P (ptV k v).max).P) (δ' : G → ℤˣ),
      Cusp.par (pt k (ptV k v).P (ptV k v).max) π = {((b, 1), 0)} ∧ b.1 1 = 1 ∧
      (∀ g ∈ (pt k (ptV k v).P (ptV k v).max).W, b.1 g = ((δ' g : ℤ) : ℂ)) ∧
      ((TotallyRealModularity.minEq W (pl k (ptV k v).P (ptV k v).max)).HasMultiplicativeReduction
        ((pl k (ptV k v).P (ptV k v).max).adicCompletionIntegers k) ↔ ∀ g ∈ Ine (ptV k v).P ⊓ Gal k, δ' g = 1) := by
  obtain ⟨nD, nA, π, rfl, w0⟩ := na k W A v hj hM
  have big : HasUniformlyBigImage k (W.map (algebraMap k Qb)) := bc k _ (ModularityOverCMFields.LocalParameterMatching.definedOver_map_algebraMap W) nD nA
  have ev := ModularityOverCMFields.LocalParameterMatching.pl_ptV_eq_self v
  have hj' : ¬ TotallyRealModularity.IsJIntegralAt₂ W (pl k (ptV k v).P (ptV k v).max) := by rwa [ev]
  obtain ⟨δ, -, -, -, -, hm⟩ := mz k W (ptV k v).P (ptV k v).max hj'
  have tri : Zz.Tri k (W.map (algebraMap k Qb)) (ptV k v).P δ := fun l _ e ρ hl t => (hm l e ρ hl t).1
  have mt := ModularityOverCMFields.LocalParameterMatching.match_of W hM
  exact ⟨π, rfl, fin_par S hs hA mz k W big π w0 _ (ptV k v).max δ hj' tri (ze k W big π w0 mt _ (ptV k v).max δ hj' tri)⟩
theorem good (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) [IsCMField k] (W : WeierstrassCurve k) {A : Isob k} (hM : IsIsobaricModular k W A) {v : TotallyRealModularity.Pl k}
    (g : TotallyRealModularity.Good W v) : HasIsobaricEpsilonExponent A v (2 * TotallyRealModularity.nP v) := by
  obtain ⟨sp, st⟩ := ModularityOverCMFields.IntegralJLocalFactor.spherical_and_satake_eq_of_good hM v g
  obtain ⟨u, hs⟩ := ModularityOverCMFields.SphericalUnramifiedParameter.par_sph pu hM.1 sp
  obtain ⟨α, β, -, -, e⟩ := ModularityOverCMFields.NonintegralJNoCM.exists_sE_eq_pair_mul_eq_one₂ W v
  have c := AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_card u
  rw [hs, st, e] at c
  have d : Multiset.card (LocalLanglandsCorrespondence.parI (ptV k v) A) = 2 := (TotallyRealModularity.UnramifiedEpsilonExponents.card_unr _ _ u).trans c.symm
  obtain ⟨c', hc⟩ := TotallyRealModularity.UnramifiedEpsilonExponents.eps_par (ptV k v) (LocalLanglandsCorrespondence.parI (ptV k v) A) u
  exact ⟨c', fun s => (hc s).trans (congrArg (fun t => c' * ((ptV k v).q : ℂ) ^ t) (TotallyRealModularity.UnramifiedEpsilonExponents.cast2 d _ s))⟩
end ModularityOverCMFields.PairFunctionalEquation₂
namespace ModularityOverCMFields
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc PairFunctionalEquation₂
open PolarisedDeformation (pt)
open TotallyRealModularity (pl)
open AutomorphicTensorProduct (Isob cf satI)
theorem expUc (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hA : ModularityOverCMFields.Z.LocalParameterDetOne₂) (bc : BigImageTrichotomyCM) (mz : TotallyRealModularity.TateModuleNonIntegralJ) (na : Zz.NotAbZ)
    (ze : Zz.ZEm) : EpsilonExponentSemistableCM := by
  intro k _ _ W _ A hM v
  refine ⟨good pu W hM, fun hm => ?_⟩
  have hj : ¬ TotallyRealModularity.IsJIntegralAt₂ W v := fun h => TotallyRealModularity.UnramifiedQuadraticLocalFactors.not_mult W v h hm
  obtain ⟨π, rfl, b, δ', φ1, -, axδ, hmu⟩ := exists_multiplicativeReduction_data S hs hA bc mz na ze W A hM v hj
  have ev := ModularityOverCMFields.LocalParameterMatching.pl_ptV_eq_self v
  have hm' : (TotallyRealModularity.minEq W (pl k (ptV k v).P (ptV k v).max)).HasMultiplicativeReduction
      ((pl k (ptV k v).P (ptV k v).max).adicCompletionIntegers k) := by rw [ev]; exact hm
  exact hasIsobaricEpsilonExponent_of_cuspidal (hasEpsilonExponent_of_underlyingPrime v π 1 (epsilonExponent_one_of_unramified_twist (x := pt k (ptV k v).P (ptV k v).max) π b δ' φ1 axδ (hmu.1 hm')))
theorem expPMc (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hA : ModularityOverCMFields.Z.LocalParameterDetOne₂) (bc : BigImageTrichotomyCM) (mz : TotallyRealModularity.TateModuleNonIntegralJ) (na : Zz.NotAbZ)
    (ze : Zz.ZEm) : ExpPMc := by
  intro k _ _ W _ A hM v hj ha h2
  obtain ⟨π, rfl, b, δ', φ1, b1, axδ, hmu⟩ := exists_multiplicativeReduction_data S hs hA bc mz na ze W A hM v hj
  have ev := ModularityOverCMFields.LocalParameterMatching.pl_ptV_eq_self v
  have ha' : (TotallyRealModularity.minEq W (pl k (ptV k v).P (ptV k v).max)).HasAdditiveReduction
      ((pl k (ptV k v).P (ptV k v).max).adicCompletionIntegers k) := by rw [ev]; exact ha
  have h2' : (2 : 𝓞 k) ∉ (pl k (ptV k v).P (ptV k v).max).asIdeal := by rwa [ev]
  exact hasIsobaricEpsilonExponent_of_cuspidal (hasEpsilonExponent_of_underlyingPrime v π 2 (epsilonExponent_two_of_ramified_twist (x := pt k (ptV k v).P (ptV k v).max) π b δ' φ1 b1 axδ
    (fun h => ha'.additiveReduction.ne (hmu.2 h).multiplicativeReduction) (TotallyRealModularity.PotentiallyMultiplicativeExponent.two_v h2')))
end ModularityOverCMFields
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open TotallyRealModularity (Good)
open TotallyRealModularity.ConstantTraceCosets
open WeilDeligneTheory (ptV Z LocalInertiaGroup)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields.PairFunctionalEquation₂
open TotallyRealModularity.RootsOfUnityModPrime TotallyRealModularity.InertiaTwelfthRoot ModularityOverCMFields.IntegralJLocalFactor
variable {k : Fld} [NumberField k]

theorem z_mul_inertia_eq (mf : IsobaricModularityOverCMFields) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T' : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (pg : TotallyRealModularity.PotentiallyGoodReduction)
    (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (B : EllipticTateModule.T.MinimalModelComparison) [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic]
    (A : AutomorphicTensorProduct.Isob k) (hM : IsIsobaricModular k W A) (v : AutomorphicTensorProduct.Pl k) (hj : TotallyRealModularity.IsJIntegralAt₂ W v) (h6 : (6 : 𝓞 k) ∉ v.asIdeal) :
    ∃ N' : Fld, (∀ σ ∈ LocalInertiaGroup k (ptV k v).P, σ ^ 12 ∈ Gal N') ∧
      (∀ σ ∈ LocalInertiaGroup k (ptV k v).P, ∀ τ ∈ LocalInertiaGroup k (ptV k v).P, σ⁻¹ * τ⁻¹ * σ * τ ∈ Gal N') ∧
      ∃ φ0 : G, φ0 ∈ (ptV k v).W ∧ WeilDeligneTheory.deg (ptV k v).k (ptV k v).P φ0 = 1 ∧
        ∀ g ∈ LocalInertiaGroup k (ptV k v).P, g ∈ Gal N' →
          Z (ptV k v) (LocalLanglandsCorrespondence.parI (ptV k v) A) 1 (φ0 * g) = Z (ptV k v) (LocalLanglandsCorrespondence.parI (ptV k v) A) 1 φ0 ∧
          Z (ptV k v) (LocalLanglandsCorrespondence.parI (ptV k v) A) 1 (φ0 * φ0 * g) = Z (ptV k v) (LocalLanglandsCorrespondence.parI (ptV k v) A) 1 (φ0 * φ0) := by
  set x := ptV k v with hx
  have hP : x.P.IsMaximal := x.max
  haveI : x.P.IsPrime := hP.isPrime
  have hov : x.P.under (𝓞 k) = v.asIdeal := x.ov
  have h23 : ∀ n : ℕ, n ∣ 6 → ((n : ℕ) : Zb) ∉ x.P := fun n hn hm => h6 (by
    obtain ⟨c, hc⟩ := hn
    have : ((n : ℕ) : 𝓞 k) ∈ v.asIdeal := by
      rw [← hov]; exact Ideal.mem_comap.2 (by simpa using hm)
    have := v.asIdeal.mul_mem_right (c : 𝓞 k) this
    rw [← Nat.cast_mul, ← hc] at this
    simpa using this)
  have h2 : (2 : Zb) ∉ x.P := by simpa using h23 2 (by norm_num)
  have h3 : (3 : Zb) ∉ x.P := by simpa using h23 3 (by norm_num)
  set ι := algebraMap k Qb
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((W.map ι).Δ) (by norm_num : 0 < 12)
  have δ0 : δ ≠ 0 := fun e => by
    rw [e, zero_pow (by norm_num), WeierstrassCurve.map_Δ] at hδ
    exact hΔ ((map_eq_zero ι).1 hδ.symm)
  have hδk : δ ^ 12 ∈ k := by rw [hδ, WeierstrassCurve.map_Δ]; exact (W.Δ).2
  set N : Fld := k ⊔ IntermediateField.adjoin ℚ {δ}
  obtain ⟨i12, icomm⟩ := inertia_pow_twelve_and_commutator_fix_root h2 h3 δ0 hδk
  have hJ := jIntegralAtPrime_of_jIntegral W v hj hov
  obtain ⟨a, ga⟩ := good12 W hΔ hP hJ h2 h3 hδ
  have Bk := goodAt_compare_good B W hΔ hP v hov
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  have fdN : FiniteDimensional ℚ N := IntermediateField.finiteDimensional_sup _ _
  have kN : k ≤ N := le_sup_left
  have O := Bk.1
  have ON : EllipticTateModule.IsEllipticCurveOver N (W.map ι) := ⟨fdN, kN O.a₁, kN O.a₂, kN O.a₃, kN O.a₄, kN O.a₆, O.ne⟩
  obtain ⟨l, lp, hl⟩ := ex_l _ hP
  haveI : Fact l.Prime := ⟨lp⟩
  obtain ⟨e, ρ, hT⟩ := ((X k _ O).2.2.2.2 l).1
  obtain ⟨hom, -, -⟩ := ((X k _ O).2.2.2.2 l).2 e ρ hT
  have hTN : EllipticTateModule.Tate N (W.map ι) e ρ := ⟨hT.1, fun g hg => hT.2 g (Gal_anti kN hg)⟩
  have un := (T l N _ e ρ x.P a ON hTN hP ga hl).1
  obtain ⟨N₀, fN₀, gN₀, hN₀⟩ := pg k _ _ O hP hJ
  have AT := fun {g : G} {d : ℕ} => @generalLinearAtP₂ k _ mf I S T' X2 B X T fa _ W _ A hM v N₀ fN₀ hN₀ g d
  obtain ⟨φ0, hφ0⟩ := exists_frob k x.P
  have hφk := hφ0.1
  have hφD : φ0 ∈ Dec x.P := (WeilDeligneTheory.frob_loc hφ0).1
  have a1 : ∀ y : Zb, φ0 • y - y ^ (GaloisComparison.qq k x.P ^ 1) ∈ x.P := fun y => by rw [pow_one]; exact hφ0.2 y
  have g2 : ∀ y : Zb, (φ0 * φ0) • y - y ^ (GaloisComparison.qq k x.P ^ 2) ∈ x.P := fun y => by
    have h1 : φ0 • φ0 • y - (φ0 • y) ^ GaloisComparison.qq k x.P ∈ x.P := hφ0.2 _
    have h2 : φ0 • y - y ^ GaloisComparison.qq k x.P ∈ x.P := hφ0.2 y
    rw [← Ideal.Quotient.eq] at h1 h2 ⊢
    rw [mul_smul, h1, map_pow, h2, ← map_pow, ← pow_mul, pow_two]
  have same : ∀ (g g' : G) (d : ℕ), g ∈ Gal k → g' ∈ Gal k →
      (∀ y : Zb, g • y - y ^ (GaloisComparison.qq k x.P ^ d) ∈ x.P) → (∀ y : Zb, g' • y - y ^ (GaloisComparison.qq k x.P ^ d) ∈ x.P) → 0 < d →
      (ρ g).val.trace = (ρ g').val.trace → Z x (LocalLanglandsCorrespondence.parI x A) 1 g = Z x (LocalLanglandsCorrespondence.parI x A) 1 g' := by
    intro g g' d hg hg' ag ag' d0 ht
    obtain ⟨_, _, _, _, _, α, β, b, p, s, hZ, hr⟩ := AT hg ag d0
    obtain ⟨_, _, _, _, _, α', β', b', p', s', hZ', hr'⟩ := AT hg' ag' d0
    have z := hZ 1 1
    have z' := hZ' 1 1
    rw [zpow_one, inv_sum p, s] at z
    rw [zpow_one, inv_sum p', s'] at z'
    have e2 : b = b' := by
      have := ((hr l e ρ hT hl).2.symm.trans ht).trans (hr' l e ρ hT hl).2
      exact_mod_cast this
    rw [z, z', e2]
  have Wl := LocalCoefficients.wlf.weil
  refine ⟨N, fun σ hσ => i12 σ hσ, fun σ hσ τ hτ => icomm σ hσ τ hτ, φ0, WeilDeligneTheory.mem_weilGroup_of_isFrob hφ0, (Wl.ker x φ0 (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ0)).2.2 hφ0,
    fun g hg gN => ?_⟩
  have r1 : ρ g = 1 := un g ⟨hg.1, gN⟩
  have m2 := mul_mem hφk hφk
  refine ⟨same _ _ 1 (mul_mem hφk hg.2) hφk (mul_inertia_smul_sub_pow_mem hφD a1 hg.1) a1 one_pos ?_,
    same _ _ 2 (mul_mem m2 hg.2) m2 (mul_inertia_smul_sub_pow_mem (mul_mem hφD hφD) g2 hg.1) g2 two_pos ?_⟩
  · rw [hom _ hφk _ hg.2, r1, mul_one]
  · rw [hom _ m2 _ hg.2, r1, mul_one]

section
open WeilDeligneTheory TotallyRealModularity.TameConductorBound TotallyRealModularity.TameEpsilonFactor TotallyRealModularity.PotentiallyGoodEpsilonExponent
set_option backward.isDefEq.respectTransparency false
variable {x : Pt}
theorem nrm_ne (r : ℂ) (g : G) : nrm x.k x.P r g ≠ 0 := by
  have q0 : (GaloisComparison.qq x.k x.P : ℂ) ≠ 0 := by
    have := WeilDeligneTheory.one_lt_residueCard₁₃ x.k x.P
    exact_mod_cast (by omega : GaloisComparison.qq x.k x.P ≠ 0)
  rw [nrm, Complex.cpow_def_of_ne_zero q0]
  exact Complex.exp_ne_zero _
theorem nrm_eq (r : ℂ) {g g' : G} (h : deg x.k x.P g = deg x.k x.P g') : nrm x.k x.P r g = nrm x.k x.P r g' := by
  simp only [nrm, h]
theorem nrm_two (r : ℂ) {g g' : G} (h : deg x.k x.P g = 1) (h' : deg x.k x.P g' = 2) :
    nrm x.k x.P r g' = nrm x.k x.P r g * nrm x.k x.P r g := by
  have q0 : (GaloisComparison.qq x.k x.P : ℂ) ≠ 0 := by
    have := WeilDeligneTheory.one_lt_residueCard₁₃ x.k x.P
    exact_mod_cast (by omega : GaloisComparison.qq x.k x.P ≠ 0)
  simp only [nrm, h, h']
  rw [← Complex.cpow_add _ _ q0]
  congr 1
  push_cast; ring
theorem z_one (a : BoundedIrreducibleWeilCharacter x.k x.P) (r : ℝ) (g : G) : Z x {((a, 0), r)} 1 g = a.1 g * nrm x.k x.P r g := by
  rw [Z_single]
  simp only [TwistedIrreducibleInvariant, Pi.mul_apply, symPowTrace_zero, mul_one]
theorem z_two (a b : BoundedIrreducibleWeilCharacter x.k x.P) (r r' : ℝ) (g : G) : Z x {((a, 0), r), ((b, 0), r')} 1 g =
    a.1 g * nrm x.k x.P r g + b.1 g * nrm x.k x.P r' g := by
  rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, map_add, Pi.add_apply, Pi.add_apply, z_one, z_one]
theorem tr_two {ρ : x.W →* Mat 2 ℂ} (u w : x.W) (h1 : (ρ (u * w)).trace = (ρ u).trace)
    (h2 : (ρ (u * u * w)).trace = (ρ (u * u)).trace) : (ρ w).trace = 2 := by
  have D0 : (ρ u).det ≠ 0 := fun h => by
    have e : ρ u * ρ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  simp only [map_mul] at h1 h2
  rw [cayley2 (ρ u)] at h2
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, h1, Fintype.card_fin] at h2
  have : (ρ u).det * ((ρ w).trace - 2) = 0 := by push_cast at h2; linear_combination -h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left D0)
theorem sum_two {α₁ α₂ u₁ u₂ : ℂ} (h1 : α₁ ≠ 0) (h2 : α₂ ≠ 0) (e1 : α₁ * u₁ + α₂ * u₂ = α₁ + α₂)
    (e2 : α₁ * α₁ * u₁ + α₂ * α₂ * u₂ = α₁ * α₁ + α₂ * α₂) : u₁ + u₂ = 2 := by
  have : α₁ * α₂ * (u₁ + u₂ - 2) = 0 := by linear_combination (α₁ + α₂) * e1 - e2
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero h1 h2))
theorem deg_I {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) : deg x.k x.P g = 0 :=
  (LocalCoefficients.Loc.WeilGroupRankOne.weil.ker x g ((LocalCoefficients.Loc.WeilGroupRankOne.weil.le x).1 hg)).1.2 hg
theorem deg_m {g h : G} (hg : g ∈ x.W) (hh : h ∈ x.W) : deg x.k x.P (g * h) = deg x.k x.P g + deg x.k x.P h :=
  LocalCoefficients.Loc.WeilGroupRankOne.weil.mul x g hg h hh
theorem eps_of {φ : Par x} (z0 : ∀ e ∈ φ, e.1.2 = 0) (d2 : SymmetricPowerDeduction.Loc.parameterDim φ = 2) (hc : ∀ e ∈ φ, ¬ IsUnramifiedIrreducible e.1.1) (N' : Fld)
    (i12 : ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ^ 12 ∈ Gal N')
    (icomm : ∀ σ ∈ LocalInertiaGroup x.k x.P, ∀ τ ∈ LocalInertiaGroup x.k x.P, σ⁻¹ * τ⁻¹ * σ * τ ∈ Gal N') {φ0 : G} (m0 : φ0 ∈ x.W)
    (d0 : deg x.k x.P φ0 = 1) (zs : ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N' → Z x φ 1 (φ0 * g) = Z x φ 1 φ0 ∧
      Z x φ 1 (φ0 * φ0 * g) = Z x φ 1 (φ0 * φ0)) (t : Valued.v ((12 : ℕ) : x.K) = 1) (h12P : ((12 : ℕ) : Zb) ∉ x.P) :
    ∃ c : ℂ, ∀ s, epsPsi x (psi x) φ s = c * (x.q : ℂ) ^ (-(((2 + 2 * nPsi x (psi x) : ℤ) : ℂ) * s)) := by
  have Wl := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have m2 : φ0 * φ0 ∈ x.W := mul_mem m0 m0
  have dd : deg x.k x.P (φ0 * φ0) = 2 := by rw [deg_m m0 m0, d0]; rfl
  have comm : ∀ σ ∈ LocalInertiaGroup x.k x.P, ∀ τ ∈ LocalInertiaGroup x.k x.P, σ⁻¹ * τ⁻¹ * σ * τ ∈ LocalInertiaGroup x.k x.P := fun σ hσ τ hτ =>
    mul_mem (mul_mem (mul_mem (inv_mem hσ) (inv_mem hτ)) hσ) hτ
  have n1 : ∀ (r : ℝ) {g : G}, g ∈ LocalInertiaGroup x.k x.P → nrm x.k x.P r (φ0 * g) = nrm x.k x.P r φ0 := fun r g hg =>
    nrm_eq _ (by rw [deg_m m0 ((Wl.le x).1 hg), deg_I hg, add_zero])
  have n2 : ∀ (r : ℝ) {g : G}, g ∈ LocalInertiaGroup x.k x.P → nrm x.k x.P r (φ0 * φ0 * g) = nrm x.k x.P r (φ0 * φ0) := fun r g hg =>
    nrm_eq _ (by rw [deg_m m2 ((Wl.le x).1 hg), deg_I hg, add_zero])
  rcases shape z0 d2 with ⟨e, hφ, he2⟩ | ⟨e₁, e₂, hφ, h₁, h₂⟩
  · obtain ⟨⟨a, j⟩, r⟩ := e
    have j0 : j = 0 := z0 _ (by rw [hφ]; exact Multiset.mem_singleton_self _)
    subst j0
    obtain ⟨n, ρ, sm', ir, bd, ea, an, -⟩ := irr_dim a
    have n2' : n = 2 := by
      have : (n : ℂ) = 2 := an.symm.trans he2
      exact_mod_cast this
    subst n2'
    have tr : ∀ y : x.W, a.1 y = (ρ y).trace := fun y => by rw [ea, ch, subgroupExtendByZero_of_mem₂ _ y.2]
    let S : Set G := {g | g ∈ LocalInertiaGroup x.k x.P ∧ g ∈ Gal N'}
    have hS : ∀ g : x.W, (g : G) ∈ S → ρ g = 1 := fun g hg => eq_one_of_trace_eq_two₂ bd (by
      obtain ⟨z1, z2⟩ := zs g hg.1 hg.2
      rw [hφ, z_one, z_one, n1 r hg.1] at z1
      rw [hφ, z_one, z_one, n2 r hg.1] at z2
      have t1 := mul_right_cancel₀ (nrm_ne _ _) z1
      have t2 := mul_right_cancel₀ (nrm_ne _ _) z2
      exact tr_two ⟨φ0, m0⟩ g (by rw [← tr, ← tr]; exact t1) (by rw [← tr, ← tr]; exact t2))
    obtain ⟨c, hc2⟩ := TotallyRealModularity.PotGoodIrreducibleCase.epsilonIrreducibleRankTwo_holds x ρ S sm' ir bd h12P hS (fun σ hσ => ⟨pow_mem hσ 12, i12 σ hσ⟩)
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
    obtain ⟨ab₁, mu₁⟩ := one_dim a₁ h₁
    obtain ⟨ab₂, mu₂⟩ := one_dim a₂ h₂
    have hm₁ := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 a₁ h₁
    have hm₂ := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 a₂ h₂
    have nz : ∀ a : BoundedIrreducibleWeilCharacter x.k x.P, a.1 1 = 1 → a.1 φ0 ≠ 0 := fun a h1 h0 => by
      have := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 a h1 φ0 m0 φ0⁻¹ (inv_mem m0)
      rw [mul_inv_cancel, h1, h0, zero_mul] at this
      exact one_ne_zero this
    have val : ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N' → a₁.1 g = 1 ∧ a₂.1 g = 1 := fun g gI gN => by
      have gW := (LocalCoefficients.Loc.WeilGroupRankOne.weil.le x).1 gI
      obtain ⟨z1, z2⟩ := zs g gI gN
      rw [hφ, z_two, z_two, n1 r₁ gI, n1 r₂ gI, hm₁ _ m0 _ gW, hm₂ _ m0 _ gW] at z1
      rw [hφ, z_two, z_two, n2 r₁ gI, n2 r₂ gI, hm₁ _ m2 _ gW, hm₂ _ m2 _ gW, hm₁ _ m0 _ m0, hm₂ _ m0 _ m0,
        nrm_two r₁ d0 dd, nrm_two r₂ d0 dd] at z2
      have this : a₁.1 g + a₂.1 g = 2 := sum_two (α₁ := a₁.1 φ0 * nrm x.k x.P r₁ φ0) (α₂ := a₂.1 φ0 * nrm x.k x.P r₂ φ0)
        (mul_ne_zero (nz a₁ h₁) (nrm_ne _ _)) (mul_ne_zero (nz a₂ h₂) (nrm_ne _ _))
        (by linear_combination z1) (by linear_combination z2)
      exact ⟨two_one (ab₁ g gW) (ab₂ g gW) this, two_one (ab₂ g gW) (ab₁ g gW) (by rw [add_comm]; exact this)⟩
    have p12 : ∀ σ ∈ LocalInertiaGroup x.k x.P, a₁.1 σ ^ 12 = 1 ∧ a₂.1 σ ^ 12 = 1 := fun σ hσ => by
      have v := val _ (pow_mem hσ 12) (i12 σ hσ)
      have σW := (LocalCoefficients.Loc.WeilGroupRankOne.weil.le x).1 hσ
      rw [mu₁ σ σW, mu₂ σ σW] at v
      exact v
    have g := (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2
    obtain ⟨c₁, hc₁⟩ := epsilon_tame_character a₁ h₁ (hc ((a₁, 0), r₁) (by rw [hφ]; simp)) (fun σ hσ => (p12 σ hσ).1) t g
    obtain ⟨c₂, hc₂⟩ := epsilon_tame_character a₂ h₂ (hc ((a₂, 0), r₂) (by rw [hφ]; simp)) (fun σ hσ => (p12 σ hσ).2) t g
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
end
end ModularityOverCMFields.PairFunctionalEquation₂
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex IsDedekindDomain
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
open WeilDeligneTheory (ptV)
noncomputable section
namespace ModularityOverCMFields
namespace PairFunctionalEquation₂
open TotallyRealModularity TotallyRealModularity.ConstantTraceCosets
theorem expPGc (mf : IsobaricModularityOverCMFields) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (pg : TotallyRealModularity.PotentiallyGoodReduction)
    (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : ExpPGc := by
  intro k _ _ W _ A hM v hj ha h6
  have hP := (ptV k v).max
  have hv : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have Bk := goodAt_compare_good EllipticTateModule.br W hW0 hP v hv
  have hJ := jIntegralAtPrime_of_jIntegral W v hj hv
  obtain ⟨N, fN, gN, hN⟩ := pg k _ _ Bk.1 hP hJ
  obtain ⟨φ1, hφ1⟩ := exists_frob k (ptV k v).P
  have a1 : ∀ y : Zb, φ1 • y - y ^ (GaloisComparison.qq k (ptV k v).P ^ 1) ∈ (ptV k v).P := fun y => by
    rw [pow_one]; exact hφ1.2 y
  obtain ⟨-, -, -, z0, d2, -⟩ := ModularityOverCMFields.IntegralJLocalFactor.generalLinearAtP₂ mf I S T X2 EllipticTateModule.br EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ fa W A hM v N fN hN hφ1.1 a1 one_pos
  have hcore := ModularityOverCMFields.IntegralJLocalFactor.core mf I S T X2 fa pg no EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br W A hM v hj ha.not_hasGoodReduction
  obtain ⟨N', i12, icomm, φ0, m0, d0, zs⟩ := z_mul_inertia_eq mf I S T X2 fa pg EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br W A hM v hj h6
  have h12 : ((12 : ℕ) : 𝓞 k) ∉ v.asIdeal := fun hm => h6 (by
    have e : ((12 : ℕ) : 𝓞 k) = 2 * (2 * 3) := by norm_num
    rw [e] at hm
    have e6 : (6 : 𝓞 k) = 2 * 3 := by norm_num
    rw [e6]
    rcases v.isPrime.mem_or_mem hm with h2 | h2
    · exact v.asIdeal.mul_mem_right _ h2
    · rcases v.isPrime.mem_or_mem h2 with h3 | h3
      · exact v.asIdeal.mul_mem_right _ h3
      · exact v.asIdeal.mul_mem_left _ h3)
  have t : Valued.v ((12 : ℕ) : (ptV k v).K) = 1 := TotallyRealModularity.PotentiallyGoodEpsilonExponent.nat_v h12
  have h12P : ((12 : ℕ) : Zb) ∉ (ptV k v).P := fun hm => h12 (by
    rw [← hv]; exact Ideal.mem_comap.2 (by rw [map_natCast]; exact hm))
  obtain ⟨c, hc⟩ := eps_of z0 d2 hcore N' i12 icomm m0 d0 zs t h12P
  have mcast : ((((2 + 2 * (nP v : ℝ)) : ℝ) : ℂ)) = (((2 + 2 * WeilDeligneTheory.nPsi (ptV k v) (WeilDeligneTheory.psi (ptV k v)) : ℤ) : ℂ)) := by
    push_cast; rfl
  exact ⟨c, fun s => by rw [mcast]; exact hc s⟩
variable {k : Fld} [NumberField k]
theorem ex_m (A : AutomorphicTensorProduct.Isob k) (u : TotallyRealModularity.Pl k) : ∃ t : ℝ, HasIsobaricEpsilonExponent A u t := by
  obtain ⟨c, A', hA, e⟩ := ArchimedeanFactorCancellation.eps_shape (ptV k u) (LocalLanglandsCorrespondence.parI (ptV k u) A)
  have h1 := ConductorDiscriminantProduct.q1 u
  refine ⟨Real.logb ((ptV k u).q : ℝ) A'⁻¹, c, fun s => ?_⟩
  rw [e s, ConductorDiscriminantProduct.cpow_q, Real.rpow_logb (by linarith) (by linarith) (inv_pos.2 hA), ArchimedeanFactorCancellation.flip_pow hA]
end PairFunctionalEquation₂
open TotallyRealModularity PairFunctionalEquation₂ SphericalUnramifiedParameter
theorem functionalEquationWithConductor_of_local_exponents (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (mf : IsobaricModularityOverCMFields) (ec : IsobaricFunctionalEquationConductor) (loz : Zz.LocalFactorIntegralJBad) (lom : Zz.LocMc) (eum : EpsilonExponentSemistableCM) (epm : ExpPMc)
    (epg : ExpPGc) : FunctionalEquationWithConductor₂ := by
  intro F _ _ _ W _
  obtain ⟨f, k, _, _, _, _, s, σ, -, -, -, hcm⟩ := RamanujanSelberg.ClauseTransportFieldIso.mod1 ℚ F
  have : IsCMField k := hcm inferInstance
  obtain ⟨A, mA⟩ := mf k (W.map (σ.symm : F →+* k))
  obtain ⟨hU, hr, hi, hG⟩ := id mA
  have hk := RealJInvariantHasseWeil.key σ W hG
  have hsat : ∀ᶠ v in Filter.cofinite, (AutomorphicTensorProduct.satI A v).prod = 1 :=
    ((gm k (W.map (σ.symm : F →+* k))).2).mono fun u hu => by
      obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k u
      have e' : pl k P hP = u := HeightOneSpectrum.ext e
      have h := (hG P hP (e' ▸ hu)).2
      have h2 : AutomorphicTensorProduct.satI A (pl k P hP) = sE (W.map (σ.symm : F →+* k)) (pl k P hP) := h
      rw [e'] at h2
      rw [h2, UnramifiedQuadraticLocalFactors.frobeniusRoots_prod_eq_one]
  have ho : ∀ v, AutomorphicRepresentationsGL.Over σ (AutomorphicRepresentationsGL.plE σ v) v := AutomorphicRepresentationsGL.over_placeTransport σ
  choose e0 he0 using fun u => ex_m A u
  let mF : TotallyRealModularity.Pl F → ℝ := fun v => if Good W v then 2 * nP (AutomorphicRepresentationsGL.plE σ v)
    else if (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) then 1 + 2 * nP (AutomorphicRepresentationsGL.plE σ v)
    else if (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers F) ∧ (6 : 𝓞 F) ∉ v.asIdeal then
      2 + 2 * nP (AutomorphicRepresentationsGL.plE σ v)
    else e0 (AutomorphicRepresentationsGL.plE σ v)
  have hmF : ∀ v, HasIsobaricEpsilonExponent A (AutomorphicRepresentationsGL.plE σ v) (mF v) := fun v => by
    obtain ⟨g1, -, -⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm goodModelTransport_holds (ho v) W
    obtain ⟨t1, -⟩ := Zz.tr σ (ho v) W
    by_cases hg : Good W v
    · simp only [mF, if_pos hg]; exact (eum k _ A mA _).1 (g1.2 hg)
    by_cases hmu : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)
    · simp only [mF, if_neg hg, if_pos hmu]; exact (eum k _ A mA _).2 (t1.1 hmu)
    by_cases ha : (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers F) ∧ (6 : 𝓞 F) ∉ v.asIdeal
    · simp only [mF, if_neg hg, if_neg hmu, if_pos ha]
      have ak := ConductorDiscriminantProduct.add_of (fun h => hg (g1.1 h)) (fun h => hmu (t1.2 h))
      have s6 := ConductorDiscriminantProduct.six (ho v) ha.2
      by_cases hj : IsJIntegralAt₂ W v
      · exact epg k _ A mA _ (UnramifiedQuadraticLocalFactors.jIntegral_map_of_over σ (ho v) W hj) ak s6
      · exact epm k _ A mA _ (fun h => hj (Zz.jIntegral_of_map σ (ho v) W h)) ak (ConductorDiscriminantProduct.two_of_six s6)
    · simp only [mF, if_neg hg, if_neg hmu, if_neg ha]; exact he0 _
  let m : TotallyRealModularity.Pl k → ℝ := fun u => mF ((AutomorphicRepresentationsGL.plE σ).symm u)
  have hm : ∀ u, HasIsobaricEpsilonExponent A u (m u) := fun u => by
    have := hmF ((AutomorphicRepresentationsGL.plE σ).symm u); rwa [Equiv.apply_symm_apply] at this
  obtain ⟨hsupp, L, Λ, w, hL, hΛ, hw, hP, hf, he⟩ := ec k A m hU hr hi hsat hm
  have hA : 0 < ∏ᶠ u, ((WeilDeligneTheory.ptV k u).q : ℝ) ^ m u := ConductorDiscriminantProduct.finprod_residueCard_rpow_pos₂ m
  set A' : ℝ := ∏ᶠ u, ((WeilDeligneTheory.ptV k u).q : ℝ) ^ m u with hAd
  have hbF : ∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v) := fun v hv =>
    RealJInvariantHasseWeil.hasse σ W W.isUnit_Δ.ne_zero v hv
  choose α β hps ha hb hg hn using fun v => HasseBoundPowerSeries.loc W v (hbF v)
  have key : ∀ v (s : ℂ), ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) A) (s - 1 / 2) =
      (1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)) := by
    intro v s
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm goodModelTransport_holds (ho v) W
    by_cases hv : Good W v
    · obtain ⟨hS, hs, -⟩ := hk v hv
      obtain ⟨u1, u2⟩ := par_sph pu hU hS
      rw [UnramifiedQuadraticLocalFactors.parameterLFactorInv_of_unramified _ _ u1, u2, hs, UnramifiedQuadraticLocalFactors.qpt, g3, sE]
      obtain ⟨h1, h2⟩ := hg v hv
      exact UnramifiedQuadraticLocalFactors.good_fac (q v) (by have := HasseBoundPowerSeries.q2 v; omega) (a W v) (α v) (β v) h1 h2 s
    · have hu : ¬ Good (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hv (g1.1 h)
      obtain ⟨-, hn2⟩ := hn v hv
      by_cases hj : IsJIntegralAt₂ W v
      · rw [(loz k _ A mA (AutomorphicRepresentationsGL.plE σ v) (UnramifiedQuadraticLocalFactors.jIntegral_map_of_over σ (ho v) W hj) hu).2 (s - 1 / 2)]
        have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv (UnramifiedQuadraticLocalFactors.not_mult W v hj), map_one])
        rw [a0, hn2]; simp
      · have hj' : ¬ IsJIntegralAt₂ (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hj (TotallyRealModularity.Zz.jIntegral_of_map σ (ho v) W h)
        obtain ⟨t1, t2⟩ := TotallyRealModularity.Zz.tr σ (ho v) W
        rw [lom k _ A mA (AutomorphicRepresentationsGL.plE σ v) hj' (s - 1 / 2), g3, show s - 1 / 2 + 1 / 2 = s by ring, hn2]
        by_cases hS : (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F)
        · rw [if_pos (t2.1 hS)]
          have a1 : α v = 1 := TotallyRealModularity.Zz.geo_eq2 (by rw [← hn2, ← hps v, TotallyRealModularity.Zz.ps_spl W v hv hS, hn2])
          rw [a1]; simp
        · rw [if_neg (fun g => hS (t2.2 g))]
          by_cases hM' : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)
          · rw [if_pos (t1.1 hM')]
            have a1 : α v = -1 := TotallyRealModularity.Zz.geo_eq2 (by rw [← hn2, ← hps v, TotallyRealModularity.Zz.ps_non W v hv hS hM', hn2])
            rw [a1]; simp
          · rw [if_neg (fun g => hM' (t1.2 g))]
            have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv hM', map_one])
            rw [a0]; simp
  have hLS : ∀ s : ℂ, 3 / 2 < s.re → L (s - 1 / 2) = W.LSeries s := fun s hs => by
    have h2 := hP (s - 1 / 2) (by simp; linarith)
    have h3 := (AutomorphicRepresentationsGL.plE σ).hasProd_iff.2 h2
    simp only [Function.comp_def, key] at h3
    exact h3.unique (HasseBoundPowerSeries.euler W hps ha hb hs)
  obtain ⟨dΛ', hf', he'⟩ := UnramifiedQuadraticLocalFactors.functional_equation_shift_half L Λ A' w (Module.finrank ℚ k) hL hΛ hA hf he
  have hd : Module.finrank ℚ k = Module.finrank ℚ F :=
    (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp).toLinearEquiv.finrank_eq
  have hq : ∀ v, ((WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) = (q v : ℝ) := fun v => by
    rw [UnramifiedQuadraticLocalFactors.qpt, (UnramifiedQuadraticLocalFactors.good_iff σ gm goodModelTransport_holds (ho v) W).2.2]
  have hdisc : discr k = discr F := NumberField.discr_eq_discr_of_algEquiv (K := k)
    (AlgEquiv.ofRingEquiv (R := ℚ) (f := σ) fun x => by simp)
  have hAe : A' = ((discr F).natAbs : ℝ) ^ 2 * ∏ᶠ v, (q v : ℝ) ^ (mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v)) :=
    ConductorDiscriminantProduct.a_eq σ mF hsupp hq (ConductorDiscriminantProduct.disc_psi k) hdisc
  refine ⟨fun s => L (s - 1 / 2), fun s => (A' : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2), fun v => mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v), w,
    hL.comp (differentiable_id.sub_const _), dΛ', hw, ConductorDiscriminantProduct.f_supp σ mF hsupp, fun v hv => ?_, fun v hv => ?_,
    fun v hv h6 => ?_, hLS, fun s hs => ?_, he'⟩
  · simp only [mF, if_pos hv]; ring
  · simp only [mF, if_neg (show ¬ Good W v from hv.not_hasGoodReduction), if_pos hv]; ring
  · simp only [mF, if_neg (show ¬ Good W v from hv.not_hasGoodReduction), if_neg hv.not_hasMultiplicativeReduction,
      if_pos (show _ ∧ _ from ⟨hv, h6⟩)]; ring
  · dsimp only
    rw [hf' s hs, hd, hAe]
theorem conductor_away_two_three_cm_field (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) (mf : IsobaricModularityOverCMFields) (loz : Zz.LocalFactorIntegralJBad)
    (lom : Zz.LocMc) (na : Zz.NotAbZ) (ze : Zz.ZEm) (bc : BigImageTrichotomyCM) (mz : TotallyRealModularity.TateModuleNonIntegralJ) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (pg : TotallyRealModularity.PotentiallyGoodReduction)
    (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : FunctionalEquationWithConductor₂ :=
  functionalEquationWithConductor_of_local_exponents pu mf functional_equation_conductor_holds loz lom (expUc pu S (TotallyRealFunctoriality.smf I) (ModularityOverCMFields.Z.localParameterDetOne_of S) bc mz na ze)
    (expPMc S (TotallyRealFunctoriality.smf I) (ModularityOverCMFields.Z.localParameterDetOne_of S) bc mz na ze) (expPGc mf I S T X2 fa pg no)
end ModularityOverCMFields
end
end
