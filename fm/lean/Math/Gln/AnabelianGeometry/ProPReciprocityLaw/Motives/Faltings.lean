import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsField
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsLattices
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsRosati

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Matrix Adelic Forms.Siegel.Galois

variable {p : ℕ} [Fact p.Prime]

theorem Adelic.ofForms_mem_span {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Family.IsPeriodMatrix Ω) {u}
    (hu : u ∈ Submodule.span ℚ_[p] (ofInt ℚ_[p] '' {A | IsHom Ω Ω A})) :
    ofForms u ∈ Submodule.span ℚ_[p] ((Matrix.map · (Int.cast : ℤ → ℚ_[p])) '' {φ | Family.IsHom Ω Ω φ}) := by
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span ofForms.toLinearMap hu)
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  exact ⟨_, (isHom_ofForms hΩ hΩ).2 hA, (ofForms_ofInt A).symm⟩

variable (p) in
theorem faltings_of_lattices (lat : AbelianUniformBounds.LatticeUniformBounds) : Faltings p := by
  intro g Ω hΩ hS
  have map (u) : ofForms (g := g) (rationalise p u) = (ofForms u).map PadicInt.Coe.ringHom :=
    (ofForms_map PadicInt.Coe.ringHom u).symm
  refine ⟨fun W hW => ?_, fun M hM => ?_⟩
  · obtain ⟨k, c, ρ, hk, hc, hρ, hW⟩ := exists_representation_of_eventually hΩ hS hW
    obtain ⟨P, h₁, h₂⟩ : ∃ P, (∀ x, ofForms P *ᵥ x ∈ W) ∧ ∀ x ∈ W, ofForms P *ᵥ x = x := by
      obtain ⟨P, hP⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
      use ofForms.symm (LinearMap.toMatrix' (W.subtype ∘ₗ P))
      simp only [AlgEquiv.apply_symm_apply, LinearMap.toMatrix'_mulVec]
      exact ⟨fun x => (P x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hP ⟨x, hx⟩)⟩
    have zero {X} (h : ∀ x, ofForms X *ᵥ x ∈ W) : (1 - P) * X = 0 :=
      ofForms.injective (ext_iff_mulVec.2 fun x => by simp [← mulVec_mulVec, sub_mulVec, h₂ _ (h x)])
    obtain ⟨u, hu, R, hPu, huR⟩ := exists_image lat hk hc hρ (zero h₁) fun σ =>
      (mul_assoc ..).trans <| zero fun x => by
        rw [map_mul, ← mulVec_mulVec, map]
        exact hW σ _ (h₁ x)
    obtain ⟨v, hv, huv⟩ := Semisimple.exists_projector hΩ _ (ofForms_mem_span hΩ hu)
    refine ⟨_, hv, by rw [← mul_assoc, huv], le_antisymm ?_ fun x hx => ⟨ofForms P *ᵥ x, ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      rw [mulVecLin_apply, ← hPu, map_mul, mul_assoc, ← mulVec_mulVec]
      exact h₁ _
    · rw [mulVecLin_apply, mulVec_mulVec, ← huR, map_mul, ← mul_assoc, huv, ← map_mul, huR, h₂ x hx]
  · obtain ⟨k, c, ρ, hk, hc, hρ, hM⟩ := exists_representation_of_eventually hΩ hS hM
    obtain ⟨M, rfl⟩ := ofForms.surjective M
    exact ofForms_mem_span hΩ <| mem_span_of_commute lat hk hc hρ fun σ =>
      ofForms.injective (by rw [map_mul ofForms, map_mul ofForms, map]; exact (hM σ).eq)

end MainClauses.AnabelianReciprocity.ProP.Motives
