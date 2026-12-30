import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.TorsionMatrixExistence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem exists_padic_matrix_of_addMonoidHom (hMx1 : TorsionMapsHaveIntegralMatrices) {l : ℕ} [Fact l.Prime] {T T' : ThetaVarietyData K Ω} {n n' : Type} [Fintype n] [Fintype n']
    (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T')
    (h1 : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (h1' : ∀ x, ι' x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    (h2' : ∀ y, y ∈ ι'.range ↔ ∃ j : ℕ, l ^ j • y = 0) (b : ThetaQuotientGroup T →+ ThetaQuotientGroup T') :
    ∃ M : Matrix n' n ℚ_[l], Mx ι ι' b M := by
  obtain ⟨⟨a, ha, -⟩, -⟩ := hMx1 (ThetaQuotientGroup T) (ThetaQuotientGroup T') l n n' ι ι' (b.comp ι.range.subtype) h1 h1' h2'
  exact ⟨a, fun x => ha x⟩

theorem tors_map {l : ℕ} [Fact l.Prime] {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {n n' : Type}
    (ι : (n → ℚ_[l]) →+ G) (ι' : (n' → ℚ_[l]) →+ G')
    (h2 : ∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0) (h2' : ∀ y, y ∈ ι'.range ↔ ∃ j : ℕ, l ^ j • y = 0)
    (u : G →+ G') {y : G} (hy : y ∈ ι.range) : u y ∈ ι'.range := by
  obtain ⟨e, he⟩ := (h2 y).1 hy
  exact (h2' _).2 ⟨e, by rw [← map_nsmul, he, map_zero]⟩

theorem mulVec_sum {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] {r : ℕ}
    (c : Fin r → ℚ_[l]) (M : Fin r → Matrix n n ℚ_[l]) (v : n → ℚ_[l]) :
    (∑ j, c j • M j) *ᵥ v = ∑ j, c j • (M j *ᵥ v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

end PadicSections.G.TorsionMatrixExistence
