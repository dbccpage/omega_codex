import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HaarMeasureAtInfinity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Kernels.FinitePart

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicArchimedeanComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.ConvolutionKernelExistence (FiniteLevelSubgroup isClopen_HM jE_mem_HM near_mem)
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (infinite_component_eq_one_of_near_zero)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

lemma continuous_placeProjection₂ (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (A.gI i : GL (Fin n) (EE k) → GL (Fin n) 𝕜) := by
  unfold UniformInfinitePlaces.gI
  refine Continuous.units_map _ ?_
  show Continuous fun X : Matrix (Fin n) (Fin n) (EE k) => X.map ((Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom)
  exact Continuous.matrix_map continuous_id ((continuous_apply i).comp A.cont)

lemma F_cont {F : GL (Fin n) 𝕜 → ℂ} (h : Cpt (ex0 F)) : Continuous F := by
  have e : F = fun x : GL (Fin n) 𝕜 => ex0 F (x.val : Fin n → Fin n → 𝕜) := by
    funext x
    have hx : IsUnit (of (x.val : Fin n → Fin n → 𝕜)) := x.isUnit
    have : hx.unit = x := Units.ext rfl
    simp [ex0, hx, this]
  rw [e]
  exact h.1.comp (f := fun x : GL (Fin n) 𝕜 => (x.val : Fin n → Fin n → 𝕜)) Units.continuous_val

theorem main : AdelicAnalysis.St_cmp → HaarMeasureProjectsToInfinity → KernelProductAsIntegralAtInfinity → KernelProductFiniteDifferenceBound → BoundedLevelElementsCompact → InfiniteKernelAsAdelicConvolution := by
  intro hcmp hA hB hD hK k _ _ _ 𝕜 _ _ _ μ ι _ A n M ρ hμ
  have Cm := hcmp k n
  refine ⟨_, hK k 𝕜 ι A n M ρ, fun N₀ F hF => ?_⟩
  obtain ⟨lam, hl, hmap⟩ := hA k n M
  obtain ⟨c, hc⟩ := hB k 𝕜 μ ι A n lam hμ hl
  obtain ⟨C, δ, hδ, hdif⟩ := hD k 𝕜 ι A n N₀ ρ F hF
  set P : GL (Fin n) (EE k) → ℂ := fun x => ∏ i, F i (A.gI i x) with hP
  have cP : Continuous P := continuous_finsetProd _ fun i _ => (F_cont (hF i).1).comp (continuous_placeProjection₂ A i)
  set α : G k n → ℂ := fun y => if y ∈ FiniteLevelSubgroup Cm M then P (glInfiniteComponent y) else 0 with hα
  have a1 : ∀ {y}, y ∈ FiniteLevelSubgroup Cm M → α y = P (glInfiniteComponent y) := fun h => by simp [hα, h]
  have a0 : ∀ {y}, y ∉ FiniteLevelSubgroup Cm M → α y = 0 := fun h => by simp [hα, h]
  have am : ∀ {y}, α y ≠ 0 → y ∈ FiniteLevelSubgroup Cm M := fun {y} h => by
    by_contra h'; exact h (a0 h')
  refine ⟨α, c, ⟨?_, ?_, ?_, fun y h => am h, ⟨C, δ, hδ, ?_⟩⟩, fun φ hφ => funext fun g => ?_⟩
  · refine Continuous.if (fun a ha => ?_) (cP.comp Cm.cont.1) continuous_const
    have : frontier (FiniteLevelSubgroup Cm M : Set (G k n)) = ∅ := (isClopen_HM Cm M).frontier_eq
    exact absurd ha (by
      have e : {y : G k n | y ∈ FiniteLevelSubgroup Cm M} = (FiniteLevelSubgroup Cm M : Set (G k n)) := rfl
      rw [e, this]; exact Set.notMem_empty a)
  · intro y hy
    refine ⟨am hy, fun i => ?_⟩
    rw [a1 (am hy)] at hy
    exact (hF i).2.2 _ (Finset.prod_ne_zero_iff.1 hy i (Finset.mem_univ i))
  · intro y x hx
    have hxm := near_mem Cm hx
    by_cases hy : y ∈ FiniteLevelSubgroup Cm M
    · rw [a1 hy, a1 ((FiniteLevelSubgroup Cm M).mul_mem hy hxm), map_mul, infinite_component_eq_one_of_near_zero hx, mul_one]
    · rw [a0 hy, a0 fun h => hy (((FiniteLevelSubgroup Cm M).mul_mem_cancel_right hxm).1 h)]
  · intro x y hx
    have hj : ∀ j : ℕ, ((jE x ^ j)⁻¹ : G k n) ∈ FiniteLevelSubgroup Cm M := fun j => (FiniteLevelSubgroup Cm M).inv_mem ((FiniteLevelSubgroup Cm M).pow_mem (jE_mem_HM Cm M x) j)
    by_cases hy : y ∈ FiniteLevelSubgroup Cm M
    · have := hdif x (glInfiniteComponent y) hx
      refine le_trans (le_of_eq ?_) this
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [a1 ((FiniteLevelSubgroup Cm M).mul_mem (hj j) hy), map_mul, map_inv, map_pow, (Cm.jE x).1]
    · have h0 : ∀ j : ℕ, α ((jE x ^ j)⁻¹ * y) = 0 := fun j => a0 fun h => hy (((FiniteLevelSubgroup Cm M).mul_mem_cancel_left (hj j)).1 h)
      simp only [h0, mul_zero, Finset.sum_const_zero, norm_zero]
      exact (norm_nonneg _).trans (hdif x 1 hx)
  · rw [hc F φ (fun i => (hF i).1) φ.continuous g]
    show _ = c * cvC α φ g
    congr 1
    unfold cvC
    set f : GL (Fin n) (EE k) → ℂ := fun x => P x * φ (g * jE x) with hf
    have cf : Continuous f := cP.mul (φ.continuous.comp (continuous_const.mul Cm.cont.2.1))
    have e1 : (fun y => α y * φ (g * y)) = (FiniteLevelSubgroup Cm M : Set (G k n)).indicator fun y => f (glInfiniteComponent y) := by
      funext y
      by_cases hy : y ∈ FiniteLevelSubgroup Cm M
      · rw [Set.indicator_of_mem (show y ∈ (FiniteLevelSubgroup Cm M : Set (G k n)) from hy), a1 hy, hf]
        have : φ (g * y) = φ (g * jE (glInfiniteComponent y)) := by
          have := hφ ((jE (glInfiniteComponent y))⁻¹ * y) (g * jE (glInfiniteComponent y)) hy
          rw [← this]; congr 1; group
        simp only [this]
      · rw [Set.indicator_of_notMem (show y ∉ (FiniteLevelSubgroup Cm M : Set (G k n)) from hy), a0 hy, zero_mul]
    rw [e1, integral_indicator (isClopen_HM Cm M).isOpen.measurableSet, ← hmap]
    exact integral_map Cm.cont.1.measurable.aemeasurable cf.aestronglyMeasurable

end GeneralLinearForms.Proofs₂.AdelicArchimedeanComparison
