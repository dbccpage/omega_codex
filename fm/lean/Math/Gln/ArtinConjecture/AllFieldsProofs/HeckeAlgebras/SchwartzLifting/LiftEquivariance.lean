import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftIndependenceStatements
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

theorem liftTranslationEquivariant_holds : ArtinAllFieldsProofs.P3_11.LiftTranslationEquivariant := by
  unfold LiftTranslationEquivariant
  intro hs G _ _ _ _ p _ O V M _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell hyp _ g Ω hΩ φ hφ hsupp
  have hφ' : (fun x => φ (g⁻¹ * x)) ∈ SchwartzModule.sub M N J0 lam :=
    SchwartzModule.stable N J0 lam (MonoidHom.id G) g φ hφ
  have hΩ' : IsCompact ((fun y => g * y) '' Ω) := hΩ.image (continuous_const.mul continuous_id)
  have hsupp' : ∀ x, φ (g⁻¹ * x) ≠ 0 → x ∈ ((fun y => g * y) '' Ω) * (N : Set G) := by
    intro x hx
    obtain ⟨c, hc, n, hn, hcn⟩ := Set.mem_mul.1 (hsupp _ hx)
    exact Set.mem_mul.2 ⟨g * c, Set.mem_image_of_mem _ hc, n, hn, by rw [mul_assoc, hcn, mul_inv_cancel_left]⟩
  filter_upwards [hs p N J Jm J0 t σ hJm hJ0 lam v ell hyp Ω hΩ φ hφ hsupp,
    hs p N J Jm J0 t σ hJm hJ0 lam v ell hyp _ hΩ' _ hφ' hsupp'] with l h1 h2
  funext x
  by_cases h : ∃ ω ∈ Ω, ∃ j ∈ J, g⁻¹ * x = ω * t ^ l * j
  · obtain ⟨ω, hω, j, hj, hx⟩ := h
    have hx' : x = g * ω * t ^ l * j := by
      rw [mul_assoc g, mul_assoc g, ← hx, mul_inv_cancel_left]
    have e1 := h1.1 ω hω ⟨j, hj⟩
    have e2 := h2.1 (g * ω) (Set.mem_image_of_mem _ hω) ⟨j, hj⟩
    simp only [inv_mul_cancel_left] at e2
    rw [← hx'] at e2
    rw [hx, e1]
    exact e2
  · have h' : ¬ ∃ ω ∈ (fun y => g * y) '' Ω, ∃ j ∈ J, x = ω * t ^ l * j := by
      rintro ⟨_, ⟨ω, hω, rfl⟩, j, hj, hx⟩
      exact h ⟨ω, hω, j, hj, by rw [hx]; simp only [mul_assoc, inv_mul_cancel_left]⟩
    simp only [SchwartzLifting.s, dif_neg h, dif_neg h']

end ArtinAllFieldsProofs.P3_11
