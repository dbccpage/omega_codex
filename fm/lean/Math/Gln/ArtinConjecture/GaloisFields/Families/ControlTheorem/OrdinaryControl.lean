import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.IntegralFormControl
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace ArtinGalois.Fam

set_option maxHeartbeats 800000 in
theorem ordinaryControlOfParts_holds : ArtinGalois.Fam.OrdinaryControlOfParts := by
  intro hH hR hL
  unfold ArtinGalois.Fam.OrdinaryControlFinOrder
  intro B D c W0 C χ f0 πU hpt hfo hu
  obtain ⟨c0, hc0⟩ := hH B D c W0 C χ f0 πU hpt hfo hu
  refine ⟨c0, fun cc hcc o => ?_⟩
  obtain ⟨lam, W, Lt, ε, U', Uw, hcl, T', hT', h1, hinj1, hcomm1⟩ := hc0 cc hcc o
  obtain ⟨hact, hR2⟩ := hR B D c cc lam W Lt ε U' Uw hcl
  obtain ⟨h2, hinj2, hcomm2⟩ := hR2 D.β
  obtain ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, hwt, hbij, hint, hL2⟩ := hL B D c lam W Lt U' Uw hcl.1 hcl.2.2.1 hact
  obtain ⟨h3, hinj3, hcomm3⟩ := hL2 D.β
  refine ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U', Uw, hwt, hbij, hint, hcl.2.2.1, h3.comp (h2.comp h1), ?_, ?_⟩
  · intro x hx h0
    apply hinj1 x hx
    apply hinj2
    apply hinj3
    simpa using h0
  · intro w j ϖ hϖ t ht φp hφ x hx
    obtain ⟨T'', hT'', hc⟩ := hcomm2 w j (T' w j) (hT' w j)
    simp only [LinearMap.comp_apply]
    rw [hcomm1 w j x hx, hc, hcomm3 w j T'' hT'' ϖ hϖ t ht φp hφ]
end ArtinGalois.Fam
