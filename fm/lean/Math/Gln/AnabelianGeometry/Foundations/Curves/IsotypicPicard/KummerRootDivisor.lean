import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.PullbackCancellation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_isDivOf_kummerRoot_pullback (hB1 : B1) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) {F E : Type} [Field F] [Field E] [Algebra k F] [Algebra k E] (ι : F →ₐ[k] E)
    (M₀ : CurveModelData k Ω F) (M : CurveModelData k Ω E) (hM₀ : M₀.ok) (hM : M.ok) (j : M₀.C.F →ₐ[Ω] M.C.F) {G : Type}
    [Group G] (ρ : G →* (M.C.F ≃ₐ[Ω] M.C.F)) (hCov : Cov M₀.C M.C j ρ)
    (hj : ∀ x : F, j (M₀.j x) = M.j (ι x)) {y : E} {f : F} {m : ℕ} {D' : B.HDiv k F} (hm : m ≠ 0)
    (hy : y ≠ 0) (hf : ι f = y ^ m) (hdiv : B.IsDivOf k F f (m • D')) :
    ∃ Dy : M.C.Dv, B.IsDivOf Ω M.C.F (M.j y) Dy ∧ ZarhinThetaJacobians.IsDivisorPullback₂ j (M₀.md D') Dy := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hy₁ : M.j y ≠ 0 := (map_ne_zero _).mpr hy
  obtain ⟨Dy, hDy⟩ := (ZarhinThetaJacobians.divisorBaseChange_base Ω M.C.F hM.2.1.1.1).2.2.1 _ hy₁
  refine ⟨Dy, hDy, ?_⟩
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf
    exact hy (pow_eq_zero_iff hm |>.mp hf.symm)
  have h1 := (hB1 p k Ω hp hU F M₀ hM₀ f (m • D') hf0).mp hdiv
  have hmd : M₀.md (m • D') = m • M₀.md D' := map_nsmul (Finsupp.mapDomain.addMonoidHom M₀.e) m D'
  rw [hmd] at h1
  have h2 : B.IsDivOf Ω M.C.F (j (M₀.j f)) (m • Dy) := by
    rw [hj, hf, map_pow]
    have h3 := isDivOf_zpow₃ hDy (m : ℤ)
    rwa [zpow_natCast, natCast_zsmul] at h3
  have hg0 : M₀.j f ≠ 0 := (map_ne_zero _).mpr hf0
  exact pullback_of_nsmul_pullback j hm (pullback_of_isDivOf_cover j ρ hCov hg0 h1 h2)

end PadicSections.G.Mv
