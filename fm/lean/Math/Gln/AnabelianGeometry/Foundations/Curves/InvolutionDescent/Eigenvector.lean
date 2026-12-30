import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.DedekindIndependence
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.EigenvectorStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open RestrictedSubfieldAction

theorem subfieldEigenvectorExists_of : SubfieldEigenvectorExists := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT N hN hNn χ hχN Z hZ hkeep hfix
  have hT1 := hT.1.1
  have hl : l.Prime := Fact.out
  have hWZ : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ Z, 𝒯.ρ g w ∈ Z := fun g hg w hw => by
    obtain ⟨z₁, hz₁⟩ := hkeep g hg ⟨w, hw⟩
    rw [← hz₁]; exact z₁.2
  obtain ⟨J', hJ'⟩ := hN
  have hNd : N ≤ 𝒯.d.ker := fun g hg => by rw [hJ'] at hg; exact (Subgroup.mem_inf.1 hg).1
  have hidx : N.relIndex 𝒯.d.ker ≠ 0 := by
    obtain ⟨a, ha⟩ := (hT.2.1.2 J').2.1
    rw [← hJ'] at ha
    rw [ha]; exact pow_ne_zero _ hl.ne_zero
  have _ := hNn
  have hfin := finite_range 𝒯 hT1 Z hWZ N hidx
    (fun g hg w hw => LevelInvolutionRestriction.apply_eq_of_mem_fx 𝒯 hT1 N hNd g hg w (hZ hw))
  letI := Fintype.ofFinite (restrictActionHom 𝒯 hT1 Z hWZ).range
  let χk : 𝒯.d.ker → kˣ := fun g => χ ⟨g, (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).2 g.2⟩
  have hχk_mul : ∀ a b : 𝒯.d.ker, χk (a * b) = χk a * χk b := fun a b => by
    rw [← map_mul]; rfl
  have hinv : ∀ (a : 𝒯.Pg) (x : 𝒯.T), 𝒯.ρ a⁻¹ (𝒯.ρ a x) = x := fun a x => by
    have h3 : 𝒯.ρ (a⁻¹ * a) x = x := by rw [inv_mul_cancel, map_one]; rfl
    rw [map_mul] at h3
    exact h3
  have hwd : ∀ g₁ g₂ : 𝒯.d.ker, restrictActionHom 𝒯 hT1 Z hWZ g₁ = restrictActionHom 𝒯 hT1 Z hWZ g₂ → χk g₁ = χk g₂ := by
    intro g₁ g₂ h
    have h1 : ∀ z : Z, 𝒯.ρ ((g₁ : 𝒯.Pg)⁻¹ * g₂) z = z := by
      intro z
      have h2 : 𝒯.ρ g₁ z = 𝒯.ρ g₂ z := congrArg (fun φ : Z ≃ₐ[k] Z => ((φ z : Z) : 𝒯.T)) h
      rw [map_mul]
      change 𝒯.ρ (g₁ : 𝒯.Pg)⁻¹ (𝒯.ρ g₂ z) = z
      rw [← h2, hinv]
    have h3 := hfix _ (mul_mem (inv_mem g₁.2) g₂.2) h1
    have h4 := hχN ⟨(g₁ : 𝒯.Pg)⁻¹ * g₂, (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' _).2 (mul_mem (inv_mem g₁.2) g₂.2)⟩ h3
    have h5 : χk (g₁⁻¹ * g₂) = 1 := h4
    rw [hχk_mul, show χk g₁⁻¹ = (χk g₁)⁻¹ by
      rw [eq_inv_iff_mul_eq_one, ← hχk_mul, inv_mul_cancel]
      exact map_one χ] at h5
    exact (inv_mul_eq_one.1 h5)
  let χb : (restrictActionHom 𝒯 hT1 Z hWZ).range → kˣ := fun σ => χk (Classical.choose σ.2)
  have hχb : ∀ (g : 𝒯.d.ker) (σ : (restrictActionHom 𝒯 hT1 Z hWZ).range),
      χb (⟨restrictActionHom 𝒯 hT1 Z hWZ g, g, rfl⟩ * σ) = χk g * χb σ := by
    intro g σ
    have hs := Classical.choose_spec σ.2
    have ht := Classical.choose_spec (⟨restrictActionHom 𝒯 hT1 Z hWZ g, g, rfl⟩ * σ).2
    change χk (Classical.choose (⟨restrictActionHom 𝒯 hT1 Z hWZ g, g, rfl⟩ * σ).2) = χk g * χk (Classical.choose σ.2)
    rw [← hχk_mul]
    apply hwd
    rw [ht, map_mul, hs]
    rfl
  obtain ⟨w, hw⟩ := EigenvectorSumNonzero.exists_sum_ne (restrictActionHom 𝒯 hT1 Z hWZ).range (fun σ => (((χb σ)⁻¹ : kˣ) : k))
    (fun σ => Units.ne_zero _)
  refine ⟨_, hw, fun g => ?_⟩
  let g' : 𝒯.d.ker := ⟨g, (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).1 g.2⟩
  let h : (restrictActionHom 𝒯 hT1 Z hWZ).range := ⟨restrictActionHom 𝒯 hT1 Z hWZ g', g', rfl⟩
  have hunit : ∀ σ : (restrictActionHom 𝒯 hT1 Z hWZ).range,
      (χk g' : k) * (((χk g' * χb σ)⁻¹ : kˣ) : k) = (((χb σ)⁻¹ : kˣ) : k) := by
    intro σ
    rw [← Units.val_mul, mul_inv_rev, mul_comm (χb σ)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  have h2 : restrictActionHom 𝒯 hT1 Z hWZ g' (∑ σ : (restrictActionHom 𝒯 hT1 Z hWZ).range,
      algebraMap k Z (((χb σ)⁻¹ : kˣ) : k) * (σ : Z ≃ₐ[k] Z) w) =
      algebraMap k Z (χk g' : k) * ∑ σ : (restrictActionHom 𝒯 hT1 Z hWZ).range,
        algebraMap k Z (((χb σ)⁻¹ : kˣ) : k) * (σ : Z ≃ₐ[k] Z) w := by
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun σ => ?_)
    rw [map_mul, AlgEquiv.commutes]
    simp only [Equiv.coe_mulLeft]
    rw [hχb g' σ, ← mul_assoc, ← map_mul, hunit σ]
    rfl
  change ((restrictActionHom 𝒯 hT1 Z hWZ g' _ : Z) : 𝒯.T) = _
  rw [h2]
  rfl

end PadicSections.G.Mv

