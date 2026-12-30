import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem fPr_of_dotProductNormCover (hCov : DotProductNormCover) : FPr := by
  intro p k Ω _ _ _ hp hU l _ hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn hDns π' hMor hWC πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac F₁' Δ' ks' hFm' hKs'
  intro E c' m hm f hf hf0
  obtain ⟨τ, hτ0, hτ⟩ := hDns m hm f hf hf0
  obtain ⟨v, hv, hx⟩ := hCov p k Ω hp hU l hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn hDns π' hMor hWC πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac F₁' Δ' ks' hFm' hKs' E c' τ hτ0
  obtain ⟨x, hx'⟩ := QuotientAddGroup.mk_surjective (cv ι ι₀ c v)
  obtain ⟨D₁, D₁', A, B', h1, h2, h3⟩ := hx x hx'
  exact ⟨x, D₁, D₁', A, B', hτ v hv x hx', h1, h2, h3⟩

end PadicSections.G.Mv
