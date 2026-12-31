import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part06

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem fMo_of_nonMaximalModulusCover (hSp4 : BicanonicalAuxiliaryB) (hY1 : Y1) (hOrY : OrY) (hRy : NoExactFormProperty) (hYK : CoverMapGenericPoints) (hCov : NonMaximalModulusCover) : FMo := by
  intro p k Ω _ _ _ hp hU l _ hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn hDns π' hMor hWC πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac hT8 hCz hNH hKk
  by_contra hMo
  obtain ⟨hMorY, ⟨A₀, hA₀⟩, hYA⟩ :=
    hYK p k Ω hp hU C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK n hn πY hπY
  have hinj : Function.Injective (ι 0) := fun x y hxy => by
    have h := congrArg (pr 0) hxy
    simpa [hPw.2.1] using h
  have hg : 2 ≤ C.g := by have := hNH.1; omega
  obtain ⟨_, hOn⟩ := hY1 p k k Ω hp hU ((r + 1) * C.g) T hT C hC1.1 T₀ Φ d η i hJ hT₀ (ι 0) hinj
    (-(n : ℤ)) (by simpa using hn) πY hπY hg
  obtain ⟨hOn1, hFind⟩ := hOn hNH
  obtain ⟨a₀, -, hKc, hGen⟩ := hYA A₀
  obtain ⟨-, hGn⟩ := hGen hA₀
  have hInj := hRy p k k Ω hp hU C hC1.1 Δ T₀ Φ d η i hJ hT₀ (n • a₀) hGn
  have hOrG := hOrY p k k Ω hp hU ((r + 1) * C.g) T hT C hC1.1 Δ πY hMorY
    ⟨A₀, _, hA₀, hKc, by simpa [map_nsmul] using hInj⟩
  obtain ⟨E, m, f, hf, hm, hf0, hSp⟩ :=
    hSp4 p k k Ω hp hU ((r + 1) * C.g) T hT hT8 hCz C hC1 hNH Δ πY hMorY hOn1 hFind ks hKk hOrG
  obtain ⟨x, D₁, hfx, hKx, h', hh', hne, hz⟩ :=
    hCov p k Ω hp hU l hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn hDns π' hMor hWC πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac hT8 hCz hNH hKk hMo E m hm f hf hf0
  exact hne (hSp x D₁ hfx hKx h' hh' hz)

end PadicSections.G.Mv
