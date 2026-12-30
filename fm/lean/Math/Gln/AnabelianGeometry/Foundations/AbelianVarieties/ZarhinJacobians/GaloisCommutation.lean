import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties Matrix

theorem matrix_eq_zero_of_torsion_map_eq_zero (hMx1 : TorsionMapsHaveIntegralMatrices) {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {l : ℕ} [Fact l.Prime]
    {n n' : Type} [Fintype n] [Fintype n'] (ι : (n → ℚ_[l]) →+ G) (ι' : (n' → ℚ_[l]) →+ G')
    (h0 : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (h0' : ∀ x, ι' x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    (hr' : ∀ y, y ∈ ι'.range ↔ ∃ j : ℕ, l ^ j • y = 0) (d : Matrix n' n ℚ_[l])
    (hd : ∀ x, ι' (d *ᵥ x) = 0) : d = 0 := by
  obtain ⟨⟨b, -, hu⟩, -⟩ := hMx1 G G' l n n' ι ι' 0 h0 h0' hr'
  have e1 : d = b := hu d (fun x => by rw [hd x]; rfl)
  have e2 : (0 : Matrix n' n ℚ_[l]) = b := hu 0 (fun x => by rw [Matrix.zero_mulVec, map_zero]; rfl)
  rw [e1, ← e2]

theorem torsionMatrix_comm (hMx1 : TorsionMapsHaveIntegralMatrices) {l : ℕ} [Fact l.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {T T' : ThetaVarietyData K Ω} {n n' : Type} [Fintype n] [Fintype n'] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T')
    (h0 : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (h0' : ∀ x, ι' x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    (hr : ∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0)
    (hr' : ∀ y, y ∈ ι'.range ↔ ∃ j : ℕ, l ^ j • y = 0)
    (ψ : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l →+ AddCommGroup.primaryComponent (ThetaQuotientGroup T') l)
    (hψ : ∀ (σ : Ω ≃ₐ[K] Ω) (y z : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l) (X : T.M) (X' : T'.M),
        (y : ThetaQuotientGroup T) = cl T X → (z : ThetaQuotientGroup T) = cl T (σ • X) → ((ψ y : ThetaQuotientGroup T')) = cl T' X' →
          ((ψ z : ThetaQuotientGroup T')) = cl T' (σ • X'))
    (a : Matrix n' n ℚ_[l])
    (ha : ∀ x (hx : ι x ∈ AddCommGroup.primaryComponent (ThetaQuotientGroup T) l), (ψ ⟨ι x, hx⟩ : ThetaQuotientGroup T') = ι' (a *ᵥ x))
    (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]) (g' : Matrix n' n' ℚ_[l]) (hg : GlS ι σ g) (hg' : GlS ι' σ g') :
    a * g = g' * a := by
  have hp : ∀ x, ι x ∈ AddCommGroup.primaryComponent (ThetaQuotientGroup T) l := fun x => (hr (ι x)).1 ⟨x, rfl⟩
  have key : ∀ x, ι' ((a * g - g' * a) *ᵥ x) = 0 := by
    intro x
    obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (ι x)
    obtain ⟨X', hX'⟩ := QuotientAddGroup.mk_surjective (ι' (a *ᵥ x))
    have e1 : ι (g *ᵥ x) = cl T (σ • A) := hg x A hA.symm
    have e2 : ι' (g' *ᵥ (a *ᵥ x)) = cl T' (σ • X') := hg' (a *ᵥ x) X' hX'.symm
    have e3 := hψ σ ⟨ι x, hp x⟩ ⟨ι (g *ᵥ x), hp _⟩ A X' hA.symm e1 ((ha x (hp x)).trans hX'.symm)
    rw [ha _ (hp _)] at e3
    rw [Matrix.sub_mulVec, map_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e3, e2, sub_self]
  exact sub_eq_zero.1 (matrix_eq_zero_of_torsion_map_eq_zero hMx1 ι ι' h0 h0' hr' _ key)

end PadicSections.G.ZarhinThetaJacobians
