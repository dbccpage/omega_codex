import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.tfjoinu
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology

theorem symm_mem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type} [Group G]
    (act : G →* (E ≃L[ℝ] E)) (Ω : Set E) (h : ∀ γ, ∀ x ∈ Ω, act γ x ∈ Ω) (γ : G) :
    ∀ x ∈ Ω, (act γ).symm x ∈ Ω := by
  intro x hx
  have e : (act γ).symm x = act γ⁻¹ x := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h1 : act γ * act γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h2 := congrArg (fun A : E ≃L[ℝ] E => A x) h1
    exact h2.symm
  rw [e]
  exact h _ x hx

end ArtinGaloisProofs.tfjoinu

open ArtinGalois.TFan ArtinGalois.TFanR Filter Topology in
theorem ArtinGalois.TFanR.unimodularFanRaysOfKoecher_holds : ArtinGalois.TFanR.UnimodularFanRaysOfKoecher := by
  unfold ArtinGalois.TFanR.UnimodularFanRaysOfKoecher
  intro hKV hBd hNet hCP hKo hCI
  intro E _ _ _ Ω G _ act hΩ hP hdet
  obtain ⟨f, hf⟩ := hKV E Ω hΩ
  have hinv : ∀ γ, ∀ x ∈ Ω, f (act γ x) = f x := by
    intro γ x hx
    rw [hf.det (act γ) (hP.1 γ) (ArtinGaloisProofs.tfjoinu.symm_mem act Ω hP.1 γ) x hx, hdet γ, inv_one, one_mul]
  obtain ⟨S, hS, hne, hSinv, hfin, R, hR, hnet⟩ :=
    hNet E Ω G act f hΩ hP hf.pos hf.cont hf.hom hf.anti hinv hf.closed
  have hSΩ : S ⊆ Ω := fun s hs => (hS hs).1
  refine ⟨argminCells Ω S, hKo E Ω S hΩ hSΩ hne hfin (hCP E Ω f hΩ.2.1 hf.sconv S hS) ?_,
    hCI E Ω S G act hP.1 hSinv⟩
  intro ℓ hℓ hb c hc
  obtain ⟨y, hy, hy1, hyc⟩ := hBd E Ω f hΩ hf ℓ hℓ hb (c / R) (div_pos hc hR)
  obtain ⟨s, hs, hsy⟩ := hnet y hy hy1
  refine ⟨s, hs, ?_⟩
  have hcl : closure Ω ⊆ {z : E | 0 ≤ ℓ z} :=
    closure_minimal hℓ (isClosed_le continuous_const ℓ.continuous)
  have h0 : 0 ≤ ℓ (R • y - s) := hcl hsy
  rw [map_sub, map_smul, smul_eq_mul] at h0
  have : R * ℓ y < c := by
    rw [lt_div_iff₀ hR] at hyc
    linarith
  linarith
