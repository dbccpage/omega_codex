import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.VanishingOrder.OrderPreservation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SemisimpleJets.TorsionPointJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.JetFunctionals.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.ExponentialTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.FiniteOrderCharacter

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
  AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder MvPowerSeries
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint dz)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1)

theorem jz_eq_translatedVector (x : Fin R → padicIntMvPowerSeries p h) : vectorAtPoint p ζ x = translatedVector₂ hζ x :=
  funext fun r => congrArg (AbsoluteGrothendieck.L0.shift p ζ) (iA_eq_zA (x r))

theorem shift_character_eq_exp_log {n : ℕ} (hn : ∀ i, ζ i ^ p ^ n = 1) {a : Fin h → ℤ_[p]} (ha : ∀ i, (p : ℤ_[p]) ^ n ∣ a i) :
    iwasawaShiftRingHom hζ (th p a) = formalSeriesExp (lg p fun i => GaussFieldAbelConverse.zc p (a i)) := by
  choose b hb using ha
  have e : a = ((p ^ n : ℕ) : ℤ_[p]) • b := funext fun i => by simp [hb i]
  have h1 : iwasawaShiftRingHom hζ (th p b) = C (TransportRankOne.evZ p ζ (TransportRankOne.iA p (th p b))) * TransportRankOne.iA p (th p b) := by
    rw [shZ_apply, ← iA_eq_zA]
    exact TransportRankOne.Res.torsionShift_iA_th hζ b
  rw [← AbsoluteGrothendieck.W71.Du.rankOneBaseCp_iota_eq, ← Sec.sc_th_ex, e, ← OpenGroupFoxCalculus.th_nsmul, map_pow, h1, mul_pow, ← map_pow,
    TransportRankOne.Res.torsion_evZ_iA_th_pow_eq_one hn, map_one, one_mul, map_pow]
  rfl

include hζ in
theorem functional_smul_eq_zero_of_characters {k : ℕ} (ψ : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] ℂ_[p]) (hψ : ∀ v ∈ as_P p h R k, ψ v = 0)
    (u : Fin R → padicComplexPowerSeries p h) (hu : ∀ a : Fin h → ℤ_[p], ψ (iwasawaShiftRingHom hζ (th p a) • u) = 0) (g : padicComplexPowerSeries p h) :
    ψ (g • u) = 0 := by
  obtain ⟨d, hd, hc⟩ := exists_mem_span_groupElements_sub_mem_orderGe hζ (k + 1) g
  have h0 : ψ ((g - d) • u) = 0 := hψ _ fun r _ =>
    (as_O p h k).mul_mem_right _ fun I hI => hc I (Nat.lt_succ_iff.2 hI)
  rw [sub_smul, map_sub, sub_eq_zero] at h0
  rw [h0]
  clear h0 hc
  induction hd using Submodule.span_induction with
  | mem d hd => obtain ⟨a, rfl⟩ := hd; exact hu a
  | zero => rw [zero_smul, map_zero]
  | add x y _ _ hx hy => rw [add_smul, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_assoc, map_smul, hx, smul_zero]

def coeffwiseValues {X : Type} (y : (X → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (u : X → Fin R → padicComplexPowerSeries p h) : Fin R → padicComplexPowerSeries p h :=
  fun r I => y fun w => coeff I (u w r)

theorem apply_functional_eq_coeffwiseValues {X : Type} (y : (X → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (u : X → Fin R → padicComplexPowerSeries p h) {k : ℕ}
    (ψ : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] ℂ_[p]) (hψ : ∀ v ∈ as_P p h R k, ψ v = 0) :
    y (fun w => ψ (u w)) = ψ (coeffwiseValues y u) := by
  have h1 := JetA.jetFunctional_eq_sum_coeff (j := k + 1) ψ fun x hx => hψ x fun r _ I hI => hx r I (Nat.lt_succ_iff.2 hI)
  have e : (fun w => ψ (u w)) = ∑ r, ∑ I ∈ (Finsupp.finite_of_degree_lt (σ := Fin h) (k + 1)).toFinset,
      ψ (Pi.single r (monomial I 1)) • fun w => coeff I (u w r) := by
    funext w
    rw [h1 (u w)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e, h1 (coeffwiseValues y u)]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rfl

section
variable {B : ClosedSurfaceGroupGalois.L0.Base p} {c : ClosedSurfaceGroupGalois.L0.Cap p B} (M : OneCuspModulePair p c) {ξ : Fin (M.d + 1 + M.e) → ℂ_[p]}
  (hξ : ∃ k : ℕ, ∀ i, ξ i ^ p ^ k = 1)

theorem jet_foxDerivative_mul {x y : c.F} (hx : x ∈ M.V) (hy : y ∈ M.V) :
    vectorAtPoint p ξ (M.D (x * y)) = vectorAtPoint p ξ (M.D x) + iwasawaShiftRingHom hξ (th p (M.ab x)) • vectorAtPoint p ξ (M.D y) := by
  have e : M.D (x * y) = M.D x + th p (M.ab x) • M.D y := M.isFoxDerivationMatrix₃.1 x hx y hy
  rw [e, jz_eq_translatedVector hξ, jz_eq_translatedVector hξ, jz_eq_translatedVector hξ, translatedVector_add₂, translatedVector_smul₂]

theorem dz_jz_eq_sub_one {z : c.F} (hz : z ∈ M.V) :
    dz p (fun r : Fin M.R => M.ab (M.b r)) ξ (vectorAtPoint p ξ (M.D z)) = iwasawaShiftRingHom hξ (th p (M.ab z)) - 1 := by
  have h3 := congrArg (iwasawaShiftRingHom hξ) (ClosedSurfaceGroupGalois.CycleJets.cycleJet_fund M.free M.pair M.isFoxDerivationMatrix₃ ⟨z, hz⟩)
  rw [map_sub, map_one, map_sum] at h3
  refine Eq.trans ?_ h3.symm
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_sub, map_one, shZ_apply, shZ_apply, ← iA_eq_zA, ← iA_eq_zA]
  rfl
end
end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
