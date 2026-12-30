import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.TransferCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.EvaluationRules

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem isHom_ab_forall_coord_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : ∀ i, IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  exact hP.2.2.1

theorem ab_surjOn_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  exact hP.2.2.2.1 a

theorem ab_one_apply₃_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) : M.ab 1 i = 0 := by
  have h := (isHom_ab_forall_coord_atEveryPrime M i).2 1 M.V.one_mem 1 M.V.one_mem
  rw [one_mul] at h
  exact left_eq_add.mp h

theorem ab_mul_apply₃_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {x y : X.F} (hx : x ∈ M.V) (hy : y ∈ M.V) (i : Fin M.h) :
    M.ab (x * y) i = M.ab x i + M.ab y i := (isHom_ab_forall_coord_atEveryPrime M i).2 x hx y hy

theorem ab_inv_apply₃_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {x : X.F} (hx : x ∈ M.V) (i : Fin M.h) :
    M.ab x⁻¹ i = - M.ab x i := by
  have h := ab_mul_apply₃_atEveryPrime M (M.V.inv_mem hx) hx i
  rw [inv_mul_cancel, ab_one_apply₃_atEveryPrime] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def abModPowKernelAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (j : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, PadicInt.toZModPow j (M.ab v i) = 0}
  mul_mem' := fun {x y} hx hy => ⟨M.V.mul_mem hx.1 hy.1, fun i => by
    rw [ab_mul_apply₃_atEveryPrime M hx.1 hy.1, map_add, hx.2 i, hy.2 i, add_zero]⟩
  one_mem' := ⟨M.V.one_mem, fun i => by rw [ab_one_apply₃_atEveryPrime, map_zero]⟩
  inv_mem' := fun {x} hx => ⟨M.V.inv_mem hx.1, fun i => by rw [ab_inv_apply₃_atEveryPrime M hx.1, map_neg, hx.2 i, neg_zero]⟩

theorem mem_abModPowKernel_iff_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (j : ℕ) (v : X.F) :
    v ∈ abModPowKernelAtEveryPrime M j ↔ v ∈ M.V ∧ ∀ i, PadicInt.toZModPow j (M.ab v i) = 0 := Iff.rfl

theorem fx4_Vk_isModPowerKernel_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (j : ℕ) : M.IsModPowerKernel j (abModPowKernelAtEveryPrime M j) := fun v => by
  rw [mem_abModPowKernel_iff_atEveryPrime]; simp only [pow_dvd_iff_toZModPow_eq_zero₃]

theorem isOpen_abModPowKernel_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (j : ℕ) : IsOpen (abModPowKernelAtEveryPrime M j : Set X.F) := by
  have hS : IsOpen (⋂ i, {v : M.V | PadicInt.toZModPow j (M.ab v i) = 0}) :=
    isOpen_iInter_of_finite fun i =>
      ((MM.isLocallyConstant_toZModPow₄ p j).comp_continuous (isHom_ab_forall_coord_atEveryPrime M i).1.domRestrict).isOpen_fiber 0
  have h := (isOpen_moduleSubgroup_atEveryPrime M).isOpenMap_subtype_val _ hS
  convert h using 1
  ext v
  simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hv; exact ⟨⟨v, hv.1⟩, hv.2, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩

noncomputable section
variable {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (k : ℕ)

def abModPow₂AtEveryPrime (v : X.F) : Fin M.h → ZMod (p ^ k) := fun i => PadicInt.toZModPow k (M.ab v i)

theorem abModPow_mul₂_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    abModPow₂AtEveryPrime M k (v * w) = abModPow₂AtEveryPrime M k v + abModPow₂AtEveryPrime M k w := by
  funext i; simp only [abModPow₂AtEveryPrime, Pi.add_apply, ab_mul_apply₃_atEveryPrime M hv hw, map_add]

theorem abModPow_inv₂_atEveryPrime {v : X.F} (hv : v ∈ M.V) : abModPow₂AtEveryPrime M k v⁻¹ = - abModPow₂AtEveryPrime M k v := by
  funext i; simp only [abModPow₂AtEveryPrime, Pi.neg_apply, ab_inv_apply₃_atEveryPrime M hv, map_neg]

def abModPowSection₃AtEveryPrime (x : Fin M.h → ZMod (p ^ k)) : X.F := Classical.choose (ab_surjOn_atEveryPrime M fun i => ((x i).val : ℤ_[p]))

theorem abModPowSection_mem₂_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) : abModPowSection₃AtEveryPrime M k x ∈ M.V :=
  (Classical.choose_spec (ab_surjOn_atEveryPrime M fun i => ((x i).val : ℤ_[p]))).1

theorem abModPow_abModPowSection₂_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) : abModPow₂AtEveryPrime M k (abModPowSection₃AtEveryPrime M k x) = x := by
  have h : M.ab (abModPowSection₃AtEveryPrime M k x) = fun i => ((x i).val : ℤ_[p]) :=
    (Classical.choose_spec (ab_surjOn_atEveryPrime M fun i => ((x i).val : ℤ_[p]))).2
  funext i
  simp only [abModPow₂AtEveryPrime, h, map_natCast, ZMod.natCast_zmod_val]

theorem mem_abModPowKernel_iff_abModPow_eq_zero_atEveryPrime {v : X.F} : v ∈ abModPowKernelAtEveryPrime M k ↔ v ∈ M.V ∧ abModPow₂AtEveryPrime M k v = 0 := by
  rw [mem_abModPowKernel_iff_atEveryPrime, funext_iff]; rfl

def modPowTransferCocycleAtEveryPrime (x : Fin M.h → ZMod (p ^ k)) (v : X.F) : X.F := abModPowSection₃AtEveryPrime M k x * v * (abModPowSection₃AtEveryPrime M k (x + abModPow₂AtEveryPrime M k v))⁻¹

theorem modPowTransferCocycle_mem_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) {v : X.F} (hv : v ∈ M.V) : modPowTransferCocycleAtEveryPrime M k x v ∈ abModPowKernelAtEveryPrime M k := by
  have h1 := M.V.mul_mem (abModPowSection_mem₂_atEveryPrime M k x) hv
  have h2 := abModPowSection_mem₂_atEveryPrime M k (x + abModPow₂AtEveryPrime M k v)
  refine (mem_abModPowKernel_iff_abModPow_eq_zero_atEveryPrime M k).2 ⟨M.V.mul_mem h1 (M.V.inv_mem h2), ?_⟩
  rw [modPowTransferCocycleAtEveryPrime, abModPow_mul₂_atEveryPrime M k h1 (M.V.inv_mem h2), abModPow_mul₂_atEveryPrime M k (abModPowSection_mem₂_atEveryPrime M k x) hv, abModPow_inv₂_atEveryPrime M k h2,
    abModPow_abModPowSection₂_atEveryPrime, abModPow_abModPowSection₂_atEveryPrime, add_neg_cancel]

theorem modPowTransferCocycle_mul_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    modPowTransferCocycleAtEveryPrime M k x (v * w) = modPowTransferCocycleAtEveryPrime M k x v * modPowTransferCocycleAtEveryPrime M k (x + abModPow₂AtEveryPrime M k v) w := by
  simp only [modPowTransferCocycleAtEveryPrime, abModPow_mul₂_atEveryPrime M k hv hw, add_assoc]
  group

theorem continuous_modPowTransferCocycle_atEveryPrime (x : Fin M.h → ZMod (p ^ k)) : Continuous fun v : M.V => modPowTransferCocycleAtEveryPrime M k x v := by
  have h : IsLocallyConstant fun v : M.V => (abModPowSection₃AtEveryPrime M k (x + abModPow₂AtEveryPrime M k v))⁻¹ :=
    (isLocallyConstant_toZModPow_of_isHom (isHom_ab_forall_coord_atEveryPrime M) k).comp fun a => (abModPowSection₃AtEveryPrime M k (x + a))⁻¹
  exact (continuous_const.mul continuous_subtype_val).mul h.continuous

theorem ev_ab_eq_character_abModPow_atEveryPrime (t : Fin M.h → ZMod (p ^ k)) (v : X.F) :
    AbsoluteGrothendieck.DeterminantFactorization.ev p (fun i => rootOfUnityAddChar k (t i)) (th p (M.ab v)) = modPowCharacter k t (abModPow₂AtEveryPrime M k v) := by
  have e := ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds_atEveryPrime (p := p) M.h).2.2 k (fun i => rootOfUnityAddChar k (t i))
    fun i => zmodCharacter_pow_prime_pow_eq_one k (t i)).2.1 (M.ab v)
  refine Eq.trans e ?_
  rw [modPowCharacter, zmodCharacter_sum]
  exact Finset.prod_congr rfl fun i _ => (zmodCharacter_mul k _ _).symm

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
