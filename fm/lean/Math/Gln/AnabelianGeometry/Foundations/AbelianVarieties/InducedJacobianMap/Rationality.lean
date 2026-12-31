import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.InducedJacobianMap.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section B

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem vl_push_apply {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (g : C.F) :
    C.vl (B.HPlace.push (ka γ) V) (γ g) = C.vl V g := by
  have e : (fun a : Ω => (B.HPlace.push (ka γ) V).1.valuation (γ g - algebraMap Ω C.F a) < 1) =
      (fun a : Ω => V.1.valuation (g - algebraMap Ω C.F a) < 1) := by
    funext a
    apply propext
    have h := B.HPlace.push_lt_iff (ka γ) V (γ g - algebraMap Ω C.F a) 1
    refine Iff.trans ?_ (h.trans ?_)
    · rw [map_one]
    · change V.1.valuation (γ.symm (γ g - algebraMap Ω C.F a)) < V.1.valuation (γ.symm 1) ↔ _
      rw [map_sub, AlgEquiv.symm_apply_apply, AlgEquiv.commutes, map_one, map_one]
  simp only [Cv.vl, e]

theorem rp_place_push_comm (hJ8 : J8) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (h0 : C.IsCurveModel)
    {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    {rp : C.CurvePlace₂ → C.CurvePlace₂} (hs : s.IsSpecializationOver (k0 K k Ω)) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (x : C.CurvePlace₂) :
    rp (B.HPlace.push (ka γ) x) = B.HPlace.push (ka γ) (rp x) := by
  have H := (hJ8 p K k Ω hp hU C h0 s u rd rp hs hR).1
  have hγ' := inv_mem_rationalAutomorphisms hγ
  apply (H _ _).2
  intro f hf hfW
  have hg : γ.symm f ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
    have := (hγ' f).1 hf
    simpa [AlgEquiv.aut_inv] using this
  have hgW : γ.symm f ∈ (rp x).1 := by
    change (ka γ).σ.symm f ∈ (rp x).1 at hfW
    exact hfW
  obtain ⟨h1, h2⟩ := (H x (rp x)).1 rfl (γ.symm f) hg hgW
  have ef : f = γ (γ.symm f) := (AlgEquiv.apply_symm_apply γ f).symm
  refine ⟨?_, ?_⟩
  · change (ka γ).σ.symm f ∈ x.1
    exact h1
  · rw [ef, vl_push_apply, vl_push_apply]
    exact h2

end B

theorem jacobianMapOverBase_of (hJ8 : J8) : JacobianMapOverBase := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C h0 hMd T Φ d η i hJ hOK γ hγ γM h1 uJ h2
  intro X X' e
  rw [h2] at e
  have m : -γM X + X' ∈ T.Λ := QuotientAddGroup.eq.mp e
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · rw [h2]
    have c1 : γM (σ • X) = σ • γM X := by
      apply i.injective
      apply Subtype.ext
      rw [h1, hJ.2.2.2.2.2.1 σ X, hJ.2.2.2.2.2.1 σ (γM X), h1, gs_divisor_push_comm h0 σ hσ hγ]
    rw [c1]
    apply QuotientAddGroup.eq.mpr
    have : -(σ • γM X) + σ • X' = σ • (-γM X + X') := by rw [smul_add, smul_neg]
    rw [this]
    exact (hOK.o4 σ).1 _ m
  · rw [h2]
    obtain ⟨u, rd, rp, hR, hred⟩ := hJ.2.2.2.2.2.2.2 s hs
    have c1 : γM (T.red s X) = T.red s (γM X) := by
      apply i.injective
      apply Subtype.ext
      rw [h1, hred, hred, h1]
      simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      funext x
      exact (rp_place_push_comm hJ8 hp hU h0 hγ hs hR x).symm
    rw [c1]
    apply QuotientAddGroup.eq.mpr
    have : -(T.red s (γM X)) + T.red s X' = T.red s (-γM X + X') := by rw [map_add, map_neg]
    rw [this]
    exact (hOK.o8 s hs).1 _ m

end PadicSections.G.Mv
