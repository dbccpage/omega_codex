import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.QuotientCharacters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.EvaluationRules
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.WeightOneKernel


namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

noncomputable section
variable {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (k : ℕ)

def abClassModPowAtEveryPrime (v : X.F) : Fin M.h → ZMod (p ^ k) := fun i => PadicInt.toZModPow k (M.ab v i)

theorem modPowerQuotientMap_mul_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    abClassModPowAtEveryPrime M k (v * w) = abClassModPowAtEveryPrime M k v + abClassModPowAtEveryPrime M k w := by
  funext i; simp only [abClassModPowAtEveryPrime, Pi.add_apply, ab_mul_apply_atEveryPrime M hv hw, map_add]

theorem modPowerQuotientMap_inv_atEveryPrime {v : X.F} (hv : v ∈ M.V) : abClassModPowAtEveryPrime M k v⁻¹ = - abClassModPowAtEveryPrime M k v := by
  funext i; simp only [abClassModPowAtEveryPrime, Pi.neg_apply, ab_inv_apply_atEveryPrime M hv, map_neg]

def abModPowSectionAtEveryPrime (x : Fin M.h → ZMod (p ^ k)) : X.F := Classical.choose (exists_mem_ab_eq₄_atEveryPrime M fun i => ((x i).val : ℤ_[p]))

theorem quotientSection_mem_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) : abModPowSectionAtEveryPrime M k x ∈ M.V :=
  (Classical.choose_spec (exists_mem_ab_eq₄_atEveryPrime M fun i => ((x i).val : ℤ_[p]))).1

theorem modPowerQuotientMap_quotientSection_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) : abClassModPowAtEveryPrime M k (abModPowSectionAtEveryPrime M k x) = x := by
  have h : M.ab (abModPowSectionAtEveryPrime M k x) = fun i => ((x i).val : ℤ_[p]) :=
    (Classical.choose_spec (exists_mem_ab_eq₄_atEveryPrime M fun i => ((x i).val : ℤ_[p]))).2
  funext i
  simp only [abClassModPowAtEveryPrime, h, map_natCast, ZMod.natCast_zmod_val]

theorem mem_modPowerKernel_iff_quotientMap_eq_zero_atEveryPrime {v : X.F} : v ∈ abModPowKernel₃AtEveryPrime M k ↔ v ∈ M.V ∧ abClassModPowAtEveryPrime M k v = 0 := by
  rw [mem_modPowerKernel_iff_atEveryPrime, funext_iff]; rfl

def transferCocycleModPowAtEveryPrime (x : Fin M.h → ZMod (p ^ k)) (v : X.F) : X.F := abModPowSectionAtEveryPrime M k x * v * (abModPowSectionAtEveryPrime M k (x + abClassModPowAtEveryPrime M k v))⁻¹

theorem sectionCocycle_mem_modPowerKernel_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) {v : X.F} (hv : v ∈ M.V) : transferCocycleModPowAtEveryPrime M k x v ∈ abModPowKernel₃AtEveryPrime M k := by
  have h1 := M.V.mul_mem (quotientSection_mem_atEveryPrime M k x) hv
  have h2 := quotientSection_mem_atEveryPrime M k (x + abClassModPowAtEveryPrime M k v)
  refine (mem_modPowerKernel_iff_quotientMap_eq_zero_atEveryPrime M k).2 ⟨M.V.mul_mem h1 (M.V.inv_mem h2), ?_⟩
  rw [transferCocycleModPowAtEveryPrime, modPowerQuotientMap_mul_atEveryPrime M k h1 (M.V.inv_mem h2), modPowerQuotientMap_mul_atEveryPrime M k (quotientSection_mem_atEveryPrime M k x) hv, modPowerQuotientMap_inv_atEveryPrime M k h2,
    modPowerQuotientMap_quotientSection_atEveryPrime, modPowerQuotientMap_quotientSection_atEveryPrime, add_neg_cancel]

theorem sectionCocycle_mul_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    transferCocycleModPowAtEveryPrime M k x (v * w) = transferCocycleModPowAtEveryPrime M k x v * transferCocycleModPowAtEveryPrime M k (x + abClassModPowAtEveryPrime M k v) w := by
  simp only [transferCocycleModPowAtEveryPrime, modPowerQuotientMap_mul_atEveryPrime M k hv hw, add_assoc]
  group

theorem continuous_sectionCocycle_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) : Continuous fun v : M.V => transferCocycleModPowAtEveryPrime M k x v := by
  have h : IsLocallyConstant fun v : M.V => (abModPowSectionAtEveryPrime M k (x + abClassModPowAtEveryPrime M k v))⁻¹ :=
    (isLocallyConstant_toZModPow_of_isHom (isHom_ab_apply_atEveryPrime M) k).comp fun a => (abModPowSectionAtEveryPrime M k (x + a))⁻¹
  exact (continuous_const.mul continuous_subtype_val).mul h.continuous

theorem ev_th_eq_quotientCharacter_atEveryPrime (t : Fin M.h → ZMod (p ^ k)) (v : X.F) :
    AbsoluteGrothendieck.DeterminantFactorization.ev p (fun i => rootOfUnityAddChar k (t i)) (th p (M.ab v)) = modPowCharacter k t (abClassModPowAtEveryPrime M k v) := by
  have e := ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds_atEveryPrime (p := p) M.h).2.2 k (fun i => rootOfUnityAddChar k (t i))
    fun i => zmodCharacter_pow_prime_pow_eq_one k (t i)).2.1 (M.ab v)
  refine Eq.trans e ?_
  rw [modPowCharacter, zmodCharacter_sum]
  exact Finset.prod_congr rfl fun i _ => (zmodCharacter_mul k _ _).symm

end

end AbsoluteGrothendieck.TransportRankOne.Cof
