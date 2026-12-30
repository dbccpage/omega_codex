import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.RamanujanIdempotent
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.Statement

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem ordinarity_glue (hC : OdC) (hB : OdB) : OdL := by
  intro p k Ω _ _ _ hp hU l _ hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ f₁ hInj τ₁ hτ₁ G _ _ Cm j ρ χ s v X₀ hcard hCm hCov hs ho hτv hX₀ hKx Δm hΔm
  obtain ⟨o1, o2, o3⟩ := ramanujanSumConvolution_holds Ω l s G χ hs ho
  refine ⟨o1, o2, o3, fun h hh hCa => ?_⟩
  obtain ⟨u, hsum, hu⟩ := hC p k Ω hp hU l hl C Cm hC1.1 hCm.1 Δ G hcard j ρ hCov Δm hΔm χ s hs ho h hh hCa
  rw [hsum]
  apply Finset.sum_eq_zero
  intro a ha
  have hla : ¬ l ∣ a := (Finset.mem_filter.mp ha).2
  obtain ⟨hu1, hu2, hu3⟩ := hu a hla
  exact hB p k Ω hp hU l hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ f₁ hInj τ₁ hτ₁ G Cm j ρ χ s v X₀ hcard hCm hCov hs ho hτv hX₀ hKx Δm hΔm a hla (u a) hu1 hu2 hu3

end PadicSections.G.Mv
