import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.LevelSetNet
open ArtinGalois.TFan ArtinGalois.TFanR

theorem levelSet_nonempty {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {f : E → ℝ} (hΩ : OpenCone Ω) (hpos : ∀ x ∈ Ω, 0 < f x)
    (hhom : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → f (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * f x) :
    {x | x ∈ Ω ∧ f x = 1}.Nonempty := by
  obtain ⟨-, -, ⟨x, hx⟩, h0, hsmul, -⟩ := hΩ
  have hne : x ≠ 0 := fun h => h0 (h ▸ hx)
  have : Nontrivial E := ⟨⟨x, 0, hne⟩⟩
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hfx := hpos x hx
  have ht : 0 < f x ^ (1 / (Module.finrank ℝ E : ℝ)) := Real.rpow_pos_of_pos hfx _
  refine ⟨_, hsmul x hx _ ht, ?_⟩
  rw [hhom x hx _ ht, ← Real.rpow_mul hfx.le]
  have he : 1 / (Module.finrank ℝ E : ℝ) * -(Module.finrank ℝ E : ℝ) = -1 := by field_simp
  rw [he, Real.rpow_neg_one, inv_mul_cancel₀ hfx.ne']

theorem symm_mem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type} [Group G]
    {Ω : Set E} (act : G →* (E ≃L[ℝ] E)) (h : ∀ γ, ∀ x ∈ Ω, act γ x ∈ Ω) (γ : G) :
    ∀ x ∈ Ω, (act γ).symm x ∈ Ω := by
  intro x hx
  have h2 := h γ⁻¹ x hx
  rw [map_inv] at h2
  exact h2

theorem levelSet_image {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type} [Group G]
    {Ω : Set E} {f : E → ℝ} (act : G →* (E ≃L[ℝ] E)) (h : ∀ γ, ∀ x ∈ Ω, act γ x ∈ Ω)
    (hinv : ∀ γ, ∀ x ∈ Ω, f (act γ x) = f x) (γ : G) :
    (act γ : E → E) '' {x | x ∈ Ω ∧ f x = 1} = {x | x ∈ Ω ∧ f x = 1} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hf⟩, rfl⟩
    exact ⟨h γ x hx, (hinv γ x hx).trans hf⟩
  · rintro y ⟨hy, hf⟩
    have hy' := symm_mem act h γ y hy
    refine ⟨(act γ).symm y, ⟨hy', ?_⟩, (act γ).apply_symm_apply y⟩
    rw [← hinv γ _ hy', (act γ).apply_symm_apply]
    exact hf

theorem levelSet_isClosed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {f : E → ℝ} (hc : ContinuousOn f Ω) (hcl : IsClosed {x | x ∈ Ω ∧ f x ≤ 1}) :
    IsClosed {x | x ∈ Ω ∧ f x = 1} := by
  have h1 := (hc.mono fun x hx => hx.1).preimage_isClosed_of_isClosed hcl
    (isClosed_singleton (x := (1 : ℝ)))
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨hx, hf⟩
    exact ⟨⟨hx, hf.le⟩, hf⟩
  · rintro ⟨⟨hx, -⟩, hf⟩
    exact ⟨hx, hf⟩

end ArtinGaloisProofs.LevelSetNet

namespace ArtinGalois.TFanR
open ArtinGalois.TFan ArtinGaloisProofs.LevelSetNet

theorem netExJ_holds : ArtinGalois.TFanR.NetExJ := by
  unfold ArtinGalois.TFanR.NetExJ ArtinGalois.TFanR.NetEx
  intro hM hI hB hN hR E _ _ _ Ω G _ act f hΩ hP hpos hcont hhom hanti hinv hcl
  obtain ⟨hsym, hzero, htri, hdc⟩ := hM E Ω hΩ
  obtain ⟨hcpt, hord⟩ := hB E Ω f hΩ hpos hcont hhom hanti hcl
  obtain ⟨hmem, hprop⟩ := hR E Ω G act hP
  obtain ⟨S, hS, hne, hSinv, hlf, hdense⟩ :=
    hN E {x | x ∈ Ω ∧ f x = 1} (hd Ω) G act (levelSet_nonempty hΩ hpos hhom)
      (levelSet_isClosed hcont hcl) (levelSet_image act hmem hinv)
      (fun x hx y hy => hsym x hx.1 y hy.1) (fun x hx => hzero x hx.1)
      (fun x hx y hy z hz => htri x hx.1 y hy.1 z hz.1)
      (hdc.mono (Set.prod_mono (fun x hx => hx.1) (fun x hx => hx.1)))
      (fun γ x _ y _ => hI E Ω (act γ) (hmem γ) (symm_mem act hmem γ) x y)
      (fun x hx R => by
        convert hcpt x hx.1 hx.2 R using 1
        ext y
        exact and_assoc)
      (fun K hK hKc => hprop K (fun x hx => (hK hx).1) hKc)
  refine ⟨S, hS, hne, hSinv, hlf, Real.exp 2, Real.exp_pos 2, ?_⟩
  intro x hx hfx
  obtain ⟨s, hs, hds⟩ := hdense x ⟨hx, hfx⟩
  exact ⟨s, hs, hord x s hx hfx (hS hs).1 (hS hs).2 2 hds⟩

end ArtinGalois.TFanR
