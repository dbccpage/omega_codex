import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueLemmas
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.GaloisActionOnRoots
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.FrobeniusCongruences
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.Chebotarev
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.NormsAtLargePrimes
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LocalParameter
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph)
open TotallyRealModularity (pl SphericalWithParameterAt sE)
noncomputable section
namespace ModularityOverCMFields.PositiveDegreeEigenvalues
open ModularityOverCMFields.Z
variable {K : Fld} [NumberField K]

theorem tr_deg {π : Cusp K (Fin 2)} {P : Ideal Zb} {hP : P.IsMaximal} {α : ℂ}
    (hz : ∀ g d a, ActsAsFrobeniusPow₂ K P g d → 0 < d → Eig π P hP g a → a = α ^ d ∨ a = α⁻¹ ^ d)
    (hE : ∀ g ∈ WeilDeligneTheory.WW K P, ∃ a, Eig π P hP g a) (hD : ∀ g d, ActsAsFrobeniusPow₂ K P g d → g ∈ WeilDeligneTheory.WW K P)
    {g : G} {d : ℕ} (h : ActsAsFrobeniusPow₂ K P g d) (h0 : 0 < d) : tr π P hP g = α ^ d + α⁻¹ ^ d := by
  obtain ⟨a, he⟩ := hE g (hD g d h)
  have e := he.2 1
  simp only [zpow_one] at e
  rcases hz g d a h h0 he with rfl | rfl
  · rw [e, inv_pow]
  · rw [e, inv_pow, inv_inv, add_comm]

theorem tr_inv {π : Cusp K (Fin 2)} {P : Ideal Zb} {hP : P.IsMaximal}
    (hE : ∀ g ∈ WeilDeligneTheory.WW K P, ∃ a, Eig π P hP g a) {g : G} (hg : g ∈ WeilDeligneTheory.WW K P) :
    tr π P hP g⁻¹ = tr π P hP g := by
  obtain ⟨a, he⟩ := hE g hg
  have e1 := he.2 1
  have e2 := he.2 (-1)
  simp only [zpow_one, zpow_neg, inv_inv] at e1 e2
  rw [e1, e2, add_comm]

theorem trace_inertia_eq_two {π : Cusp K (Fin 2)} {P : Ideal Zb} {hP : P.IsMaximal} {α : ℂ} (hα : α ≠ 0)
    (hz : ∀ g d a, ActsAsFrobeniusPow₂ K P g d → 0 < d → Eig π P hP g a → a = α ^ d ∨ a = α⁻¹ ^ d)
    (hE : ∀ g ∈ WeilDeligneTheory.WW K P, ∃ a, Eig π P hP g a)
    (hM : ∀ g ∈ WeilDeligneTheory.WW K P, ∀ h ∈ WeilDeligneTheory.WW K P, tr π P hP (g * h) + tr π P hP (g⁻¹ * h) = tr π P hP g * tr π P hP h)
    (hD : ∀ g d, ActsAsFrobeniusPow₂ K P g d → g ∈ WeilDeligneTheory.WW K P) (hI : Ine P ⊓ Gal K ≤ WeilDeligneTheory.WW K P) {φ : G} (hφ : IsFrob K P φ)
    {τ : G} (hτ : τ ∈ Ine P ⊓ Gal K) : tr π P hP τ = 2 := by
  have key : ∀ d, 0 < d → α ^ d + α⁻¹ ^ d ≠ 0 → tr π P hP τ = 2 := fun d h0 hs => by
    have h := frobeniusDegree_pow hφ d
    have e := hM _ (hD _ _ h) τ (hI hτ)
    have e3 : (φ ^ d)⁻¹ * τ = (τ⁻¹ * φ ^ d)⁻¹ := by group
    rw [e3, tr_inv hE (hD _ _ (frobeniusDegree_inertia_inv_mul h hτ)), tr_deg hz hE hD (frobeniusDegree_mul_inertia h hτ) h0,
      tr_deg hz hE hD (frobeniusDegree_inertia_inv_mul h hτ) h0, tr_deg hz hE hD h h0] at e
    exact (mul_left_cancel₀ hs (by rw [← e]; ring)).symm
  rcases pair_ne hα with h | h
  · exact key 1 one_pos h
  · exact key 2 two_pos h

theorem exists_sE_eq_pair_norm_eq_one (W : WeierstrassCurve K) [W.IsElliptic] (v : TotallyRealModularity.Pl K) (hv : TotallyRealModularity.Good W v) :
    ∃ α : ℂ, sE W v = {α, α⁻¹} ∧ ‖α‖ = 1 := by
  obtain ⟨α, β, h1, h2, h3⟩ := TotallyRealModularity.SatoTateDeduction.exists_sE_eq_pair_mul_eq_one W v
  have hb := TotallyRealModularity.RealJInvariantHasseWeil.hasse (RingEquiv.refl K) W W.isUnit_Δ.ne_zero v hv
  have hq : 0 < √(TotallyRealModularity.q v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast TotallyRealModularity.SatoTateDeduction.q_pos v)
  have hn : ‖α‖ = 1 := norm_one (b := (TotallyRealModularity.a W v : ℝ) / √(TotallyRealModularity.q v : ℝ)) h2 (by rw [h3]; push_cast; rfl)
    (by rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]; exact hb)
  exact ⟨α, by rw [h1, eq_inv_of_mul_eq_one_right h2], hn⟩
end ModularityOverCMFields.PositiveDegreeEigenvalues
namespace ModularityOverCMFields.Z
open ModularityOverCMFields.PositiveDegreeEigenvalues
theorem finOf : FinOf := fun hA hB hZ K _ _ W _ hBig π w0 hMt P hP hG => by
  obtain ⟨α, hα, hn⟩ := exists_sE_eq_pair_norm_eq_one W _ hG
  have h0 : α ≠ 0 := fun h => by simp [h] at hn
  have hz := hZ K W hBig π w0 hMt P hP hG α hα hn
  obtain ⟨hE, hM, hD, hI⟩ := (hA K π w0.2.2).1 P hP
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob K P
  have hl := hB K π w0 P hP fun τ hτ => trace_inertia_eq_two h0 hz hE hM hD hI hφ hτ
  have h1 : ActsAsFrobeniusPow₂ K P φ 1 := by simpa using frobeniusDegree_pow hφ 1
  obtain ⟨a, he⟩ := hE φ (hD _ _ h1)
  have ha := hz φ 1 a h1 one_pos he
  simp only [pow_one] at ha
  have hna : ‖a‖ = 1 := by rcases ha with rfl | rfl <;> simp [hn]
  have hq : (1 : ℝ) < GaloisComparison.qq K P := by exact_mod_cast one_lt_residueCard₁₂ P
  have hs : ∀ b : ℂ, ‖b‖ = 1 → b ^ 2 ≠ (GaloisComparison.qq K P : ℂ) := fun b hb e => by
    have := congrArg norm e
    simp [hb] at this
    linarith
  rcases ((hl.2 φ a hφ he).2) with ⟨-, s1, s2⟩ | e | e
  · refine ⟨s1, s2.trans ?_⟩
    rw [hα]
    rcases ha with rfl | rfl
    · rfl
    · rw [inv_inv, Multiset.pair_comm]
  · exact absurd e (hs a hna)
  · exact absurd e (hs a⁻¹ (by simp [hna]))
end ModularityOverCMFields.Z
namespace ModularityOverCMFields
open ModularityOverCMFields.Z
theorem loc4Of' (hKG : KummerTwoPrimes) (hKI : IndependentNotPrimePower) (hKH : KummerTwoElementsImplication) (hFld : FldZOf) (hBc : BaseChangeCMReduction) (hZC : CongruenceReduction) (hZE : EigenvalueReduction) (hLB : InertiaTrivialSphericalOrSteinberg)
    (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) :
    LGp → MatchingExtendsToAllGoodPlaces := fun hLG => by
  have hA : LocalParameterDetOne₂ := localParameterDetOne_of S
  have hCU : TotallyRealModularity.CuspCM := TotallyRealModularity.cuspCMOf TotallyRealModularity.chebotarevDegreeOne_holds
  have hF : FrobeniusPowerFieldExists := hFld fa genericTorsionForLargePrimes_holds imOf
  have hB : BcZ := hBc bw x2 tb hCU TotallyRealModularity.cc w0 wt ex hA hLB
  have hC : GoodPlaceCongruence := hZC hLG TotallyRealModularity.gm imIrr hA hLB hF hB
  have hU : KummerSupportProblemTwoElements := kummer_reduction hKG (hKH hKG hKI) kummerTwoPowerRootMoved_holds ra rb rc chb
  exact finOf hA hLB (hZE hU chb iota hC)
end ModularityOverCMFields
