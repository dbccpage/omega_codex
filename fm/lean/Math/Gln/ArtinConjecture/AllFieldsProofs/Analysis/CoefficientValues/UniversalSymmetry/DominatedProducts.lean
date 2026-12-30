import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p : ℕ} [Fact p.Prime]

theorem under_prod {X Y : Type} {𝔅₁ : Set (X → ℂ_[p])} {𝔅₂ : Set (Y → ℂ_[p])} {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    {A : X → ℂ_[p]} {B : Y → ℂ_[p]} (hA : Under 𝔅₁ c₁ A) (hB : Under 𝔅₂ c₂ B) :
    Under {g | ∃ g₁ ∈ 𝔅₁, ∃ g₂ ∈ 𝔅₂, g = fun k : X × Y => g₁ k.1 * g₂ k.2} (c₁ * c₂) fun k : X × Y => A k.1 * B k.2 := by
  classical
  intro d r hr hd
  have fx : ∀ (φ : X × Y → ℂ_[p]), Finsupp.linearCombination ℂ_[p] φ d = d.sum fun k c => c • φ k :=
    fun φ => Finsupp.linearCombination_apply _ _
  have step : ∀ g₁ ∈ 𝔅₁, ‖Finsupp.linearCombination ℂ_[p] (fun k : X × Y => g₁ k.1 * B k.2) d‖ ≤ c₂ * r := by
    intro g₁ h1
    have conv : ∀ b : Y → ℂ_[p],
        Finsupp.linearCombination ℂ_[p] b (d.sum fun k c => Finsupp.single k.2 (c * g₁ k.1)) =
          Finsupp.linearCombination ℂ_[p] (fun k : X × Y => g₁ k.1 * b k.2) d := fun b => by
      rw [map_finsuppSum, fx]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finsupp.linearCombination_single, smul_eq_mul]
      ring
    rw [← conv B]
    exact hB _ r hr fun g₂ h2 => by rw [conv g₂]; exact hd _ ⟨g₁, h1, g₂, h2, rfl⟩
  have conv : ∀ b : X → ℂ_[p],
      Finsupp.linearCombination ℂ_[p] b (d.sum fun k c => Finsupp.single k.1 (c * B k.2)) =
        Finsupp.linearCombination ℂ_[p] (fun k : X × Y => b k.1 * B k.2) d := fun b => by
    rw [map_finsuppSum, fx]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finsupp.linearCombination_single, smul_eq_mul]
    ring
  rw [mul_assoc, ← conv A]
  exact hA _ (c₂ * r) (mul_nonneg h₂ hr) fun g₁ h1 => by rw [conv g₁]; exact step g₁ h1

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
