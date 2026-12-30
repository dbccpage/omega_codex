import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.Part02
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem push_pullback_eq_self {C Cm : Cv k Ω} {G : Type} [Group G] (j : C.F →ₐ[Ω] Cm.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (hCov : Cov C Cm j ρ)
    (hMp : ∀ W : Cm.CurvePlace₂, (und j W).1 = W.1.comap (j : C.F →+* Cm.F))
    (hFF : B.IsFunField Ω C.F) (hFFm : B.IsFunField Ω Cm.F) {D : C.Dv} {D' : Cm.Dv}
    (hPu : ZarhinThetaJacobians.IsDivisorPullback₂ j D D') (g : G) : B.HDiv.push (ka (ρ g)) D' = D' := by
  set s := ka (ρ g) with hs
  ext W
  obtain ⟨W₀, rfl⟩ : ∃ W₀, B.HPlace.push s W₀ = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply]
  set V := und j W₀ with hVdef
  have hV : W₀.1.comap (j : C.F →+* Cm.F) = V.1 := (hMp W₀).symm
  have hfixj : ∀ x : C.F, (ρ g).symm (j x) = j x := fun x => by
    have h := (hCov.2.2.2.2 (j x)).1 ⟨x, rfl⟩ g
    rw [AlgEquiv.symm_apply_eq]; exact h.symm
  have hV' : (B.HPlace.push s W₀).1.comap (j : C.F →+* Cm.F) = V.1 := by
    rw [← hV]
    ext x
    simp only [ValuationSubring.mem_comap, B.HPlace.push, hs, ka]
    show (ρ g).symm (j x) ∈ W₀.1 ↔ j x ∈ W₀.1
    rw [hfixj]
  obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds Ω C.F hFF V
  obtain ⟨⟨u, hu, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds Ω Cm.F hFFm W₀
  have hsu : B.IsUnif (B.HPlace.push s W₀) (s.σ u) := by
    have h := B.IsUnif.of_push s.inv (B.HPlace.push s W₀) (t := u) (by rw [B.HPlace.inv_push]; exact hu)
    simpa [B.ConstantPreservingAut₃.inv] using h
  have h1 := hPu W₀ V t u hV ht hu
  have h2 := hPu (B.HPlace.push s W₀) V t (s.σ u) hV' ht hsu
  have hjt : s.σ.symm (j t) = j t := by
    show (ρ g).symm (j t) = j t
    exact hfixj t
  have h3 := (B.HPlace.push_eq_iff s W₀ ((j t) ^ (D V)) ((s.σ u) ^ (D' (B.HPlace.push s W₀)))).1
    (by rw [map_zpow₀, map_zpow₀]; exact h2)
  rw [map_zpow₀ s.σ.symm, map_zpow₀ s.σ.symm, RingEquiv.symm_apply_apply, hjt, map_zpow₀, map_zpow₀,
    h1] at h3
  have hu0 : 0 < W₀.1.valuation u := by
    rw [zero_lt_iff]; exact B.Voc_unif_ne_zero W₀ hu
  exact (zpow_right_injective₀ hu0 (ne_of_lt hu.1)) h3

end PadicSections.G.Mv
