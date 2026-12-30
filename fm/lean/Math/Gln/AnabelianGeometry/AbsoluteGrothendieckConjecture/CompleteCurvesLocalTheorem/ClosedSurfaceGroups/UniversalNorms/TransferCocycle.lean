import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem isHom_ab_forall_coord {X : Ctx p} (M : Mod X) : ∀ i, IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := exists_pair_foxDerivationMatrix₂ M
  exact hP.2.2.1

theorem ab_surjOn {X : Ctx p} (M : Mod X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := exists_pair_foxDerivationMatrix₂ M
  exact hP.2.2.2.1 a

theorem ab_one_apply₃ {X : Ctx p} (M : Mod X) (i : Fin M.h) : M.ab 1 i = 0 := by
  have h := (isHom_ab_forall_coord M i).2 1 M.V.one_mem 1 M.V.one_mem
  rw [one_mul] at h
  exact left_eq_add.mp h

theorem ab_mul_apply₃ {X : Ctx p} (M : Mod X) {x y : X.F} (hx : x ∈ M.V) (hy : y ∈ M.V) (i : Fin M.h) :
    M.ab (x * y) i = M.ab x i + M.ab y i := (isHom_ab_forall_coord M i).2 x hx y hy

theorem ab_inv_apply₃ {X : Ctx p} (M : Mod X) {x : X.F} (hx : x ∈ M.V) (i : Fin M.h) :
    M.ab x⁻¹ i = - M.ab x i := by
  have h := ab_mul_apply₃ M (M.V.inv_mem hx) hx i
  rw [inv_mul_cancel, ab_one_apply₃] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def abModPowKernel {X : Ctx p} (M : Mod X) (j : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, PadicInt.toZModPow j (M.ab v i) = 0}
  mul_mem' := fun {x y} hx hy => ⟨M.V.mul_mem hx.1 hy.1, fun i => by
    rw [ab_mul_apply₃ M hx.1 hy.1, map_add, hx.2 i, hy.2 i, add_zero]⟩
  one_mem' := ⟨M.V.one_mem, fun i => by rw [ab_one_apply₃, map_zero]⟩
  inv_mem' := fun {x} hx => ⟨M.V.inv_mem hx.1, fun i => by rw [ab_inv_apply₃ M hx.1, map_neg, hx.2 i, neg_zero]⟩

theorem mem_abModPowKernel_iff {X : Ctx p} (M : Mod X) (j : ℕ) (v : X.F) :
    v ∈ abModPowKernel M j ↔ v ∈ M.V ∧ ∀ i, PadicInt.toZModPow j (M.ab v i) = 0 := Iff.rfl

theorem fx4_Vk_isModPowerKernel {X : Ctx p} (M : Mod X) (j : ℕ) : M.IsModPowerKernel j (abModPowKernel M j) := fun v => by
  rw [mem_abModPowKernel_iff]; simp only [pow_dvd_iff_toZModPow_eq_zero₃]

theorem abModPowKernel_le {X : Ctx p} (M : Mod X) (j : ℕ) : abModPowKernel M j ≤ M.V := fun _ hv => hv.1

theorem isOpen_abModPowKernel {X : Ctx p} (M : Mod X) (j : ℕ) : IsOpen (abModPowKernel M j : Set X.F) := by
  have hS : IsOpen (⋂ i, {v : M.V | PadicInt.toZModPow j (M.ab v i) = 0}) :=
    isOpen_iInter_of_finite fun i =>
      ((MM.isLocallyConstant_toZModPow₄ p j).comp_continuous (isHom_ab_forall_coord M i).1.domRestrict).isOpen_fiber 0
  have h := (isOpen_moduleSubgroup M).isOpenMap_subtype_val _ hS
  convert h using 1
  ext v
  simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hv; exact ⟨⟨v, hv.1⟩, hv.2, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩

noncomputable section
variable {X : Ctx p} (M : Mod X) (k : ℕ)

def abModPow₂ (v : X.F) : Fin M.h → ZMod (p ^ k) := fun i => PadicInt.toZModPow k (M.ab v i)

theorem abModPow_mul₂ {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    abModPow₂ M k (v * w) = abModPow₂ M k v + abModPow₂ M k w := by
  funext i; simp only [abModPow₂, Pi.add_apply, ab_mul_apply₃ M hv hw, map_add]

theorem abModPow_inv₂ {v : X.F} (hv : v ∈ M.V) : abModPow₂ M k v⁻¹ = - abModPow₂ M k v := by
  funext i; simp only [abModPow₂, Pi.neg_apply, ab_inv_apply₃ M hv, map_neg]

def abModPowSection₃ (x : Fin M.h → ZMod (p ^ k)) : X.F := Classical.choose (ab_surjOn M fun i => ((x i).val : ℤ_[p]))

theorem abModPowSection_mem₂ (x : Fin M.h → ZMod (p ^ k)) : abModPowSection₃ M k x ∈ M.V :=
  (Classical.choose_spec (ab_surjOn M fun i => ((x i).val : ℤ_[p]))).1

theorem abModPow_abModPowSection₂ (x : Fin M.h → ZMod (p ^ k)) : abModPow₂ M k (abModPowSection₃ M k x) = x := by
  have h : M.ab (abModPowSection₃ M k x) = fun i => ((x i).val : ℤ_[p]) :=
    (Classical.choose_spec (ab_surjOn M fun i => ((x i).val : ℤ_[p]))).2
  funext i
  simp only [abModPow₂, h, map_natCast, ZMod.natCast_zmod_val]

theorem mem_abModPowKernel_iff_abModPow_eq_zero {v : X.F} : v ∈ abModPowKernel M k ↔ v ∈ M.V ∧ abModPow₂ M k v = 0 := by
  rw [mem_abModPowKernel_iff, funext_iff]; rfl

def modPowTransferCocycle (x : Fin M.h → ZMod (p ^ k)) (v : X.F) : X.F := abModPowSection₃ M k x * v * (abModPowSection₃ M k (x + abModPow₂ M k v))⁻¹

theorem modPowTransferCocycle_mem (x : Fin M.h → ZMod (p ^ k)) {v : X.F} (hv : v ∈ M.V) : modPowTransferCocycle M k x v ∈ abModPowKernel M k := by
  have h1 := M.V.mul_mem (abModPowSection_mem₂ M k x) hv
  have h2 := abModPowSection_mem₂ M k (x + abModPow₂ M k v)
  refine (mem_abModPowKernel_iff_abModPow_eq_zero M k).2 ⟨M.V.mul_mem h1 (M.V.inv_mem h2), ?_⟩
  rw [modPowTransferCocycle, abModPow_mul₂ M k h1 (M.V.inv_mem h2), abModPow_mul₂ M k (abModPowSection_mem₂ M k x) hv, abModPow_inv₂ M k h2,
    abModPow_abModPowSection₂, abModPow_abModPowSection₂, add_neg_cancel]

theorem modPowTransferCocycle_mul (x : Fin M.h → ZMod (p ^ k)) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    modPowTransferCocycle M k x (v * w) = modPowTransferCocycle M k x v * modPowTransferCocycle M k (x + abModPow₂ M k v) w := by
  simp only [modPowTransferCocycle, abModPow_mul₂ M k hv hw, add_assoc]
  group

theorem continuous_modPowTransferCocycle (x : Fin M.h → ZMod (p ^ k)) : Continuous fun v : M.V => modPowTransferCocycle M k x v := by
  have h : IsLocallyConstant fun v : M.V => (abModPowSection₃ M k (x + abModPow₂ M k v))⁻¹ :=
    (isLocallyConstant_toZModPow_of_isHom (isHom_ab_forall_coord M) k).comp fun a => (abModPowSection₃ M k (x + a))⁻¹
  exact (continuous_const.mul continuous_subtype_val).mul h.continuous

theorem ev_ab_eq_character_abModPow (t : Fin M.h → ZMod (p ^ k)) (v : X.F) :
    AbsoluteGrothendieck.DeterminantFactorization.ev p (fun i => rootOfUnityAddChar k (t i)) (th p (M.ab v)) = modPowCharacter k t (abModPow₂ M k v) := by
  have e := ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) M.h).2.2 k (fun i => rootOfUnityAddChar k (t i))
    fun i => zmodCharacter_pow_prime_pow_eq_one k (t i)).2.1 (M.ab v)
  refine Eq.trans e ?_
  rw [modPowCharacter, zmodCharacter_sum]
  exact Finset.prod_congr rfl fun i _ => (zmodCharacter_mul k _ _).symm

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
