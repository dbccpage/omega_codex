import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BoundedKernelOperators

open Complex MeasureTheory Filter
open scoped Classical Topology

namespace GeneralLinearForms.Proofs₂.KernelTransferPartOne
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

theorem main : IntegrableKernelOperatorBounded → AnnihilatedVectorsClosedInvariant := by
  intro cjL k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 i F hμ hU hF
  obtain ⟨_, hlin, K, hK0, hK⟩ := cjL k 𝕜 μ ι A f.n i F hμ hF.1 (by simpa using hF.2 0)
  have hzero : cJ μ A i F ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = 0 := by
    have := hlin (-1) 0 0
    simp only [smul_zero, add_zero] at this
    have h2 : cJ μ A i F ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = -cJ μ A i F ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) + cJ μ A i F ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) := by
      simpa using this
    simpa using h2
  let 𝒰₀ : Submodule ℂ (AdelicBoundedContinuous k f.n) :=
    { carrier := {w | w ∈ 𝒰 ∧ ∀ x g, cJ μ A i F (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) g = 0}
      add_mem' := fun {a b} ha hb => ⟨𝒰.add_mem ha.1 hb.1, fun x g => by
        have := congrFun (hlin 1 (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) a) (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) b)) g
        rw [one_smul, one_smul] at this
        rw [map_add, this, Pi.add_apply, ha.2 x g, hb.2 x g, add_zero]⟩
      zero_mem' := ⟨𝒰.zero_mem, fun x g => by rw [map_zero, hzero]; rfl⟩
      smul_mem' := fun c a ha => ⟨𝒰.smul_mem c ha.1, fun x g => by
        have := congrFun (hlin c (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) a) 0) g
        rw [add_zero, hzero, add_zero] at this
        rw [map_smul, this, Pi.smul_apply, ha.2 x g, smul_zero]⟩ }
  have hmem : ∀ w, w ∈ 𝒰₀ ↔ w ∈ 𝒰 ∧ ∀ x g, cJ μ A i F (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) g = 0 := fun w => Iff.rfl
  refine ⟨𝒰₀, ⟨?_, fun v hv => ?_⟩, hmem⟩
  ·
    refine isClosed_of_closure_subset fun w hw => ?_
    have hwU : w ∈ 𝒰 := hU.1.closure_subset_iff.2 (fun v hv => hv.1) hw
    refine ⟨hwU, fun x g => ?_⟩
    by_contra hne
    have hpos : 0 < ‖cJ μ A i F (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) g‖ := norm_pos_iff.2 hne
    obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.1 hw (‖cJ μ A i F (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) g‖ / (K + 1)) (by positivity)
    have h1 := congrFun (hlin (-1) (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v) (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w)) g
    rw [Pi.add_apply, Pi.smul_apply, hv.2 x g, smul_zero, zero_add] at h1
    have h2 := hK ((-1 : ℂ) • RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v + RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) g
    rw [h1] at h2
    have h3 : ‖(-1 : ℂ) • RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v + RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w‖ ≤ dist w v := by
      have : (-1 : ℂ) • RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v + RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w = RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) (w - v) := by
        rw [map_sub]; simp [sub_eq_add_neg, add_comm]
      rw [this, dist_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun y => ?_
      exact (w - v).norm_coe_le_norm _
    have h4 : ‖cJ μ A i F (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) g‖ ≤ K * dist w v := h2.trans (mul_le_mul_of_nonneg_left h3 hK0)
    have h5 : K * dist w v ≤ (K + 1) * dist w v := by nlinarith [dist_nonneg (x := w) (y := v)]
    have h6 : (K + 1) * dist w v < ‖cJ μ A i F (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) g‖ := by
      rw [lt_div_iff₀ (by positivity)] at hd
      linarith
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hU.2 v hv.1
    refine ⟨h1, h2, h3, fun x => ⟨h4 x, fun y g => ?_⟩⟩
    have := hv.2 (y * x) g
    have e : RankinSelbergDefinitions.RightTranslationOperator₂ (jE (y * x)) v = RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v) := by
      show RtH (jE (y * x)) v = RtH (jE y) (RtH (jE x) v)
      rw [map_mul, map_mul, ContinuousLinearMap.mul_apply]
    rwa [e] at this

end GeneralLinearForms.Proofs₂.KernelTransferPartOne
