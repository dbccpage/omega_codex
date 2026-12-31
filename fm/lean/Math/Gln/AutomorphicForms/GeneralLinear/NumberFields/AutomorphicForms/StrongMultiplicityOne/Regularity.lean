import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Steps
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
variable [AdeleTopologyProperties k]

namespace reg
theorem rightTranslate_apply_eq (y : G k n) (w : AdelicBoundedContinuous k n) (g : G k n) : RightTranslationOperator₂ y w g = w (g * y) := rfl
theorem rightTranslate_rightTranslate_eq_mul (g y : G k n) (w : AdelicBoundedContinuous k n) : RightTranslationOperator₂ g (RightTranslationOperator₂ y w) = RightTranslationOperator₂ (g * y) w := by
  ext x; simp only [rightTranslate_apply_eq, mul_assoc]

theorem one (X : Type) [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] (D : X → ℂ) (u : X → G k n) (hD : Integrable D m) (hu : Measurable u) :
    ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w, Λ w = ∫ x, D x * w (u x) ∂m := by
  have itg : ∀ w : AdelicBoundedContinuous k n, Integrable (fun x => D x * w (u x)) m := fun w =>
    hD.mul_bdd (c := ‖w‖) (w.continuous.measurable.comp hu).aestronglyMeasurable (.of_forall fun _ => w.norm_coe_le_norm _)
  let L : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∫ x, D x * w (u x) ∂m
      map_add' := fun w w' => by
        simp only [BoundedContinuousFunction.add_apply, mul_add]; exact integral_add (itg w) (itg w')
      map_smul' := fun c w => by
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
        exact integral_const_mul c _ }
  refine ⟨L.mkContinuous (∫ x, ‖D x‖ ∂m) fun w => Proofs₂.GlobalArchimedeanVectors_cjC.bd hD _ _ fun x _ => w.norm_coe_le_norm _, fun w => ⟨?_, fun β hβ hc w' hw' g => ?_⟩, fun w => rfl⟩
  · show Continuous fun g => ∫ x, D x * w (u x * g) ∂m
    exact continuous_of_dominated (fun g => (itg (RightTranslationOperator₂ g w)).1)
      (fun g => .of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _)) (hD.norm.mul_const ‖w‖)
      (.of_forall fun x => continuous_const.mul (w.continuous.comp (continuous_const_mul _)))
  · show ∫ x, D x * w' (u x * g) ∂m = ∫ y, β y * ∫ x, D x * w (u x * (g * y)) ∂m ∂Measure.haar
    have hb : Integrable β (Measure.haar : Measure (G k n)) := hβ.integrable_of_hasCompactSupport hc
    have hf : Integrable (Function.uncurry fun x y => D x * β y * w (u x * (g * y))) (m.prod Measure.haar) :=
      (hD.mul_prod hb).mul_bdd (c := ‖w‖)
        (w.continuous.measurable.comp ((hu.comp measurable_fst).mul (measurable_snd.const_mul g))).aestronglyMeasurable
        (.of_forall fun _ => w.norm_coe_le_norm _)
    have := integral_integral_swap hf
    simp only [hw', ← integral_const_mul, mul_assoc] at this ⊢
    rw [this]
    simp only [mul_left_comm (D _)]

theorem two (C : Set (G k n)) [CompactSpace C] (l : C(C, ℂ) →L[ℂ] ℂ) :
    ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w, Λ w = l (w.toContinuousMap.restrict C) := by
  let L : AdelicBoundedContinuous k n →ₗ[ℂ] C(C, ℂ) :=
    { toFun := fun w => w.toContinuousMap.restrict C
      map_add' := fun w w' => rfl
      map_smul' := fun c w => rfl }
  let R : AdelicBoundedContinuous k n →L[ℂ] C(C, ℂ) := L.mkContinuous 1 fun w => by
    rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => w.norm_coe_le_norm _
  have hR : ∀ w : AdelicBoundedContinuous k n, Continuous fun g => R (RightTranslationOperator₂ g w) := fun w =>
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      show Continuous fun p : G k n × C => w (p.2.1 * p.1)
      exact w.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))
  refine ⟨l.comp R, fun w => ⟨l.continuous.comp (hR w), fun β hβ hc w' hw' g => ?_⟩, fun w => rfl⟩
  have hF : Integrable (fun y => β y • R (RightTranslationOperator₂ (g * y) w)) (Measure.haar : Measure (G k n)) :=
    (hβ.smul ((hR w).comp (continuous_const_mul g))).integrable_of_hasCompactSupport hc.smul_right
  have e : R (RightTranslationOperator₂ g w') = ∫ y, β y • R (RightTranslationOperator₂ (g * y) w) ∂Measure.haar := by
    ext c
    have := (ContinuousMap.evalCLM ℂ c).integral_comp_comm hF
    refine Eq.trans ?_ this
    refine (hw' (c.1 * g)).trans ?_
    simp only [mul_assoc]
    rfl
  show l (R (RightTranslationOperator₂ g w')) = ∫ y, β y * l (R (RightTranslationOperator₂ (g * y) w)) ∂Measure.haar
  rw [e, ← l.integral_comp_comm hF]
  simp only [map_smul, smul_eq_mul]

theorem three (S : Set (AdelicBoundedContinuous k n →L[ℂ] ℂ)) (hS : ∀ Λ ∈ S, Reg Λ) : IsCarrierOfGoodSubmodule {w | ∀ Λ ∈ S, cf Λ w = 0} := by
  let P : Submodule ℂ (AdelicBoundedContinuous k n) :=
    { carrier := {w | ∀ Λ ∈ S, cf Λ w = 0}
      add_mem' := fun {a b} ha hb Λ h => funext fun g => by
        have h1 := congrFun (ha Λ h) g
        have h2 := congrFun (hb Λ h) g
        simp only [cf, map_add, Pi.zero_apply] at h1 h2 ⊢
        rw [h1, h2, add_zero]
      zero_mem' := fun Λ h => funext fun g => by simp only [cf, map_zero, Pi.zero_apply]
      smul_mem' := fun c a ha Λ h => funext fun g => by
        have h1 := congrFun (ha Λ h) g
        simp only [cf, map_smul, Pi.zero_apply] at h1 ⊢
        rw [h1, smul_zero] }
  refine ⟨P, ⟨?_, fun w hw y Λ h => funext fun g => ?_, fun w hw β hβ hc w' hw' Λ h => funext fun g => ?_⟩, rfl⟩
  · have : (P : Set (AdelicBoundedContinuous k n)) = ⋂ Λ ∈ S, ⋂ g, {w | Λ (RightTranslationOperator₂ g w) = 0} := by
      ext w
      simp only [Set.mem_iInter]
      exact forall₂_congr fun Λ _ => funext_iff
    rw [this]
    exact isClosed_biInter fun Λ _ => isClosed_iInter fun g => isClosed_eq (Λ.continuous.comp (RightTranslationOperator₂ g).continuous) continuous_const
  · have := congrFun (hw Λ h) (g * y)
    rwa [cf, ← rightTranslate_rightTranslate_eq_mul] at this
  · rw [(hS Λ h w).2 β hβ hc w' hw' g, hw Λ h]
    simp

theorem dif (a : G k n) : ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w g, cf Λ w g = w (a * g) - w g := by
  obtain ⟨Λ, h1, h2⟩ := one Bool Measure.count (fun b => if b then 1 else -1) (fun b => if b then a else (1 : G k n)) Integrable.of_finite
    (measurable_of_finite _)
  refine ⟨Λ, h1, fun w g => ?_⟩
  rw [cf, h2, integral_count]
  simp [rightTranslate_apply_eq, sub_eq_add_neg]

theorem cst (i : ℕ) : ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w g, cf Λ w g = RankinSelbergDefinitions.avg fun x : Blk n i → Ad k => w (uni x * g) := by
  have := (Main.Top.adelicAnalysis_average_holds k (Blk n i)).prob
  obtain ⟨Λ, h1, h2⟩ := @one k _ _ n _ (Blk n i → Ad k) MeasurableSpace.pi ((RankinSelbergDefinitions.muP k (Blk n i)).restrict (Set.univ.pi fun _ => RankinSelbergDefinitions.D0 k)) _
    (fun _ => 1) uni (integrable_const _) (@Continuous.measurable _ _ _ MeasurableSpace.pi _ _ _ _ _ Proofs₂.SmoothVectorInvariantSpace.cont_uni)
  refine ⟨Λ, h1, fun w g => ?_⟩
  rw [cf, h2]
  simp only [one_mul]
  rfl

theorem four : IsCarrierOfGoodSubmodule (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n)) := by
  have := three {Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ | Reg Λ ∧ ∀ w ∈ CentralInvariantCuspForms, cf Λ w = 0} fun _ h => h.1
  convert this using 1
  refine Set.Subset.antisymm (fun w hw Λ h => h.2 w hw) fun w hw => ?_
  have d : ∀ a : G k n, (∀ v ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n)), ∀ g, v (a * g) = v g) → ∀ g, w (a * g) = w g := fun a ha g => by
    obtain ⟨Λ, h1, h2⟩ := dif a
    have := congrFun (hw Λ ⟨h1, fun v hv => funext fun g => by rw [h2, ha v hv, sub_self]; rfl⟩) g
    rwa [h2, Pi.zero_apply, sub_eq_zero] at this
  refine ⟨⟨fun γ g hγ => d _ (fun v hv g => hv.1.1 γ g hγ) g, fun i h0 h1 g => ?_⟩, fun x g => d _ (fun v hv g => hv.2 x g) g⟩
  obtain ⟨Λ, h1', h2⟩ := cst (k := k) (n := n) i
  rw [← h2]
  exact congrFun (hw Λ ⟨h1', fun v hv => funext fun g => by rw [h2, hv.1.2 i h0 h1]; rfl⟩) g
end reg

theorem reg (_hn : 0 < n) : St_reg k n := ⟨reg.one, reg.two, reg.three, reg.four⟩

end GeneralLinearForms.MultOne
