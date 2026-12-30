import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section

namespace Grand.Weight

open MeasureTheory Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

structure IsState (μ : C(X, ℝ) → ℝ) : Prop where
  add (f g) : μ (f + g) = μ f + μ g
  smul (c : ℝ) (f) : μ (c • f) = c * μ f
  le {f : C(X, ℝ)} {c : ℝ} : (∀ x, f x ≤ c) → μ f ≤ c

theorem isState_eval (x : X) : IsState fun f : C(X, ℝ) => f x := ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => h x⟩

theorem convex_states : Convex ℝ {μ : C(X, ℝ) → ℝ | IsState μ} := fun μ (h : IsState μ) ν (k : IsState ν) a b p q e =>
  ⟨fun _ _ => by simp [h.add, k.add]; ring, fun _ _ => by simp [h.smul, k.smul]; ring, fun {_ c} l => mem_Iic.1 (convex_Iic c (h.le l) (k.le l) p q e)⟩

namespace IsState

variable {μ : C(X, ℝ) → ℝ} (h : IsState μ) {f g : C(X, ℝ)} {c : ℝ}
include h

theorem neg (f) : μ (-f) = -μ f := by simpa using h.smul (-1) f

theorem sub (f g) : μ (f - g) = μ f - μ g := by simp [sub_eq_add_neg, h.add, h.neg]

theorem mono (l : ∀ x, f x ≤ g x) : μ f ≤ μ g := sub_nonpos.1 (h.sub .. ▸ h.le (by simpa))

theorem abs_le (l : ∀ x, |f x| ≤ c) : |μ f| ≤ c :=
  abs_le'.2 ⟨h.le fun x => (abs_le'.1 (l x)).1, h.neg f ▸ h.le fun x => (abs_le'.1 (l x)).2⟩

theorem exists_measure [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂ν = μ f := by
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    ⟨⟨⟨fun f => μ f.1, fun f g => h.add f.1 g.1⟩, fun c f => h.smul c f.1⟩, fun _ _ l => h.mono l⟩
  have e (f : C(X, ℝ)) : ∫ x, f x ∂RealRMK.rieszMeasure Λ = μ f := RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨_, isProbabilityMeasure_iff_real.2 ?_, inferInstance, e⟩
  simpa using (e 1).trans ((h.le (by simp)).antisymm (neg_le_neg_iff.1 (h.neg 1 ▸ h.le (c := -1) (by simp))))

end IsState

variable [CompactSpace X]

theorem isCompact_states : IsCompact {μ : C(X, ℝ) → ℝ | IsState μ} := by
  refine (isCompact_univ_pi fun f : C(X, ℝ) => isCompact_Icc (a := -‖f‖) (b := ‖f‖)).of_isClosed_subset ?_
    fun μ (h : IsState μ) f _ => abs_le.1 (h.abs_le f.norm_coe_le_norm)
  refine isClosed_iff_frequently.2 fun μ h => ?_
  have t f := (continuous_apply f).tendsto μ
  exact ⟨fun f g => tendsto_nhds_unique_of_frequently_eq (t _) ((t f).add (t g)) (h.mono fun _ h => IsState.add h ..),
    fun c f => tendsto_nhds_unique_of_frequently_eq (t _) ((t f).const_mul c) (h.mono fun _ h => IsState.smul h ..),
    fun l => le_of_tendsto_of_frequently (t _) (h.mono fun _ h => IsState.le h l)⟩

theorem exists_state_of_ae {Ω I : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {f : I → C(X, ℝ)} {g : I → Ω → ℝ}
    (k : ∀ i, Integrable (g i) ν) (h : ∀ᵐ ω ∂ν, ∃ x, ∀ i, f i x = g i ω) : ∃ μ, IsState μ ∧ ∀ i, μ (f i) = ∫ ω, g i ω ∂ν := by
  suffices ({μ : C(X, ℝ) → ℝ | IsState μ} ∩ ⋂ i, {μ | μ (f i) = ∫ ω, g i ω ∂ν}).Nonempty by simpa [Set.Nonempty]
  refine isCompact_states.inter_iInter_nonempty _ (fun i => isClosed_eq (by fun_prop) (by fun_prop)) fun s => ?_
  have c := isCompact_states.image (f := LinearMap.funLeft ℝ ℝ fun i : s => f i) (continuous_pi fun _ => continuous_apply _)
  obtain ⟨μ, m, e⟩ := (convex_states.linear_image _).integral_mem (f := fun ω (i : s) => g i ω) c.isClosed
    (h.mono fun ω ⟨x, e⟩ => ⟨_, isState_eval x, funext fun i => e i⟩) (.of_eval fun i => k i)
  exact ⟨μ, m, mem_iInter₂.2 fun i m => (congrFun e ⟨i, m⟩).trans (eval_integral (fun i : s => k i) _)⟩

end Grand.Weight
