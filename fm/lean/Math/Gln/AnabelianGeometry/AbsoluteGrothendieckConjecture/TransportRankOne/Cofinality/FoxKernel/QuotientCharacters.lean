import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.CoefficientFiltration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.CharacterOrthogonality

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

noncomputable section
variable {X : Ctx p} (M : Mod X) (k : ℕ)

def abClassModPow (v : X.F) : Fin M.h → ZMod (p ^ k) := fun i => PadicInt.toZModPow k (M.ab v i)

theorem modPowerQuotientMap_mul {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    abClassModPow M k (v * w) = abClassModPow M k v + abClassModPow M k w := by
  funext i; simp only [abClassModPow, Pi.add_apply, ab_mul_apply M hv hw, map_add]

theorem modPowerQuotientMap_inv {v : X.F} (hv : v ∈ M.V) : abClassModPow M k v⁻¹ = - abClassModPow M k v := by
  funext i; simp only [abClassModPow, Pi.neg_apply, ab_inv_apply M hv, map_neg]

def abModPowSection (x : Fin M.h → ZMod (p ^ k)) : X.F := Classical.choose (exists_mem_ab_eq₄ M fun i => ((x i).val : ℤ_[p]))

theorem quotientSection_mem (x : Fin M.h → ZMod (p ^ k)) : abModPowSection M k x ∈ M.V :=
  (Classical.choose_spec (exists_mem_ab_eq₄ M fun i => ((x i).val : ℤ_[p]))).1

theorem modPowerQuotientMap_quotientSection (x : Fin M.h → ZMod (p ^ k)) : abClassModPow M k (abModPowSection M k x) = x := by
  have h : M.ab (abModPowSection M k x) = fun i => ((x i).val : ℤ_[p]) :=
    (Classical.choose_spec (exists_mem_ab_eq₄ M fun i => ((x i).val : ℤ_[p]))).2
  funext i
  simp only [abClassModPow, h, map_natCast, ZMod.natCast_zmod_val]

theorem mem_modPowerKernel_iff_quotientMap_eq_zero {v : X.F} : v ∈ abModPowKernel₃ M k ↔ v ∈ M.V ∧ abClassModPow M k v = 0 := by
  rw [mem_modPowerKernel_iff, funext_iff]; rfl

def transferCocycleModPow (x : Fin M.h → ZMod (p ^ k)) (v : X.F) : X.F := abModPowSection M k x * v * (abModPowSection M k (x + abClassModPow M k v))⁻¹

theorem sectionCocycle_mem_modPowerKernel (x : Fin M.h → ZMod (p ^ k)) {v : X.F} (hv : v ∈ M.V) : transferCocycleModPow M k x v ∈ abModPowKernel₃ M k := by
  have h1 := M.V.mul_mem (quotientSection_mem M k x) hv
  have h2 := quotientSection_mem M k (x + abClassModPow M k v)
  refine (mem_modPowerKernel_iff_quotientMap_eq_zero M k).2 ⟨M.V.mul_mem h1 (M.V.inv_mem h2), ?_⟩
  rw [transferCocycleModPow, modPowerQuotientMap_mul M k h1 (M.V.inv_mem h2), modPowerQuotientMap_mul M k (quotientSection_mem M k x) hv, modPowerQuotientMap_inv M k h2,
    modPowerQuotientMap_quotientSection, modPowerQuotientMap_quotientSection, add_neg_cancel]

theorem sectionCocycle_mul (x : Fin M.h → ZMod (p ^ k)) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    transferCocycleModPow M k x (v * w) = transferCocycleModPow M k x v * transferCocycleModPow M k (x + abClassModPow M k v) w := by
  simp only [transferCocycleModPow, modPowerQuotientMap_mul M k hv hw, add_assoc]
  group

theorem continuous_sectionCocycle (x : Fin M.h → ZMod (p ^ k)) : Continuous fun v : M.V => transferCocycleModPow M k x v := by
  have h : IsLocallyConstant fun v : M.V => (abModPowSection M k (x + abClassModPow M k v))⁻¹ :=
    (isLocallyConstant_toZModPow_of_isHom (isHom_ab_apply M) k).comp fun a => (abModPowSection M k (x + a))⁻¹
  exact (continuous_const.mul continuous_subtype_val).mul h.continuous

def modPowCharacter {h : ℕ} (t x : Fin h → ZMod (p ^ k)) : ℂ_[p] := rootOfUnityAddChar k (∑ i, t i * x i)

theorem quotientCharacter_add {h : ℕ} (t x x' : Fin h → ZMod (p ^ k)) :
    modPowCharacter k t (x + x') = modPowCharacter k t x * modPowCharacter k t x' := by
  simp only [modPowCharacter, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem zmodCharacter_pow_prime_pow_eq_one (a : ZMod (p ^ k)) : rootOfUnityAddChar k a ^ p ^ k = 1 := by
  rw [zmodCharacter_apply, ← pow_mul, mul_comm, pow_mul, eps_pow_prime_pow_eq_one, one_pow]

theorem ev_th_eq_quotientCharacter (t : Fin M.h → ZMod (p ^ k)) (v : X.F) :
    AbsoluteGrothendieck.DeterminantFactorization.ev p (fun i => rootOfUnityAddChar k (t i)) (th p (M.ab v)) = modPowCharacter k t (abClassModPow M k v) := by
  have e := ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) M.h).2.2 k (fun i => rootOfUnityAddChar k (t i))
    fun i => zmodCharacter_pow_prime_pow_eq_one k (t i)).2.1 (M.ab v)
  refine Eq.trans e ?_
  rw [modPowCharacter, zmodCharacter_sum]
  exact Finset.prod_congr rfl fun i _ => (zmodCharacter_mul k _ _).symm

end
end AbsoluteGrothendieck.TransportRankOne.Cof
