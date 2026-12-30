import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.CauchyKernel
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
open Complex MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker

theorem continuation_link_holds : ArchimedeanWhittakerTheory.R.Link := by
  intro X _ _ _ U V x A B hU hUc hV hVn hVU h1 h2 h3 h4 p hp
  obtain ⟨p₀, hp₀⟩ := hVn
  set l : ℂ → X := fun z => p₀ + z • (p - p₀) with hl
  have hlc : Continuous l := by fun_prop
  have hld : Differentiable ℂ l := by fun_prop
  have hconv : Convex ℝ (l ⁻¹' U) := by
    intro z hz w hw α β hα hβ hαβ
    have hr : ∀ (r : ℝ) (y : X), r • y = (r : ℂ) • y := fun r y => (Complex.coe_smul r y).symm
    have e : l (α • z + β • w) = α • l z + β • l w := by
      obtain rfl : β = 1 - α := by linarith
      simp only [hl, hr, Complex.real_smul]
      push_cast
      module
    change l (α • z + β • w) ∈ U
    rw [e]
    exact hUc hz hw hα hβ hαβ
  have := UnitaryWhittaker.CauchyKernelIntegral.core (Ω := l ⁻¹' U) (V := l ⁻¹' V) (x := x) (A := fun s z => A s (l z)) (B := fun s z => B s (l z))
    (hU.preimage hlc) hconv.isPreconnected (hV.preimage hlc) ⟨0, by simpa [hl] using hp₀⟩ (preimage_mono hVU)
    (fun z hz => h1 (l z) hz)
    (fun s => ⟨fun hs => ((h2 s).1 hs).comp hld.differentiableOn fun _ h => h,
      fun hs => ((h2 s).2 hs).comp hld.differentiableOn fun _ h => h⟩)
    (fun a b ha z hz => by
      obtain ⟨C, hC⟩ := h3 a b ha (l z) hz
      exact ⟨C, hlc.continuousAt.eventually hC⟩)
    (fun z hz => h4 (l z) hz) 1 (by simpa [hl] using hp)
  have e1 : l 1 = p := by simp [hl]
  simpa only [e1] using this

end UnitaryWhittaker
