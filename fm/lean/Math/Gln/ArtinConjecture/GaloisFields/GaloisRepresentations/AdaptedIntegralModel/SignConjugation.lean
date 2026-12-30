import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.AdaptedBasis
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.ClusterPoint
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.MatricesNearIdentity
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix Topology
open AutomorphyLiftingStatement
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section Lemmas₂
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Bd.conj_sub {Z Z' M : Matrix ι ι K} (hZZ : Z * Z' = 1) {c₁ c₂ δ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂)
    (hδ : 0 ≤ δ) (hZ : Bd Z c₁) (hZ' : Bd Z' c₂) (hM : Bd (M - 1) δ) : Bd (Z * M * Z' - 1) (c₁ * δ * c₂) := by
  have e : Z * M * Z' - 1 = Z * (M - 1) * Z' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hZZ]
  rw [e]
  exact (hZ.mul hM h1 hδ).mul hZ' (mul_nonneg h1 hδ) h2

theorem cont_conj {Γ : Type} [TopologicalSpace Γ] [One Γ] {H : Set Γ} {R : Γ → Matrix ι ι K}
    (h : ∀ ε > 0, ∃ U ∈ 𝓝 (1 : Γ), ∀ g ∈ U, g ∈ H → Bd (R g - 1) ε) (Z Z' : Matrix ι ι K) (hZZ : Z * Z' = 1) :
    ∀ ε > 0, ∃ U ∈ 𝓝 (1 : Γ), ∀ g ∈ U, g ∈ H → Bd (Z * R g * Z' - 1) ε := by
  intro ε hε
  obtain ⟨c₁, h1, hZ⟩ := Bd.exists Z
  obtain ⟨c₂, h2, hZ'⟩ := Bd.exists Z'
  obtain ⟨U, hU, hUb⟩ := h (ε / ((c₁ + 1) * (c₂ + 1))) (by positivity)
  refine ⟨U, hU, fun g hg hgH => ?_⟩
  have hc1 : 0 ≤ c₁ + 1 := by linarith
  have hc2 : 0 ≤ c₂ + 1 := by linarith
  have hb := Bd.conj_sub (c₁ := c₁ + 1) (c₂ := c₂ + 1) hZZ hc1 hc2 (by positivity) (hZ.mono (by linarith))
    (hZ'.mono (by linarith)) (hUb g hg hgH)
  refine hb.mono (le_of_eq ?_)
  field_simp

theorem lim_pow {y : Matrix ι ι K} (hy : IsNearIdentity y) (p : ℕ) (hp : ‖(p : K)‖ < 1) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, Bd (y ^ p ^ m - 1) ε := by
  obtain ⟨c, hc1, hc0, hc⟩ := hy.exists_bd
  intro ε hε
  set q := max ‖(p : K)‖ c
  have hq1 : q < 1 := max_lt hp hc1
  have hq0 : 0 ≤ q := le_max_of_le_right hc0
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hq1
  refine ⟨M, fun m hm => (Bd.bd_pow_prime_pow_sub_one p hp hc0 hc1 hc m).mono ?_⟩
  calc c * q ^ m ≤ 1 * q ^ M := mul_le_mul hc1.le (pow_le_pow_of_le_one hq0 hq1.le hm) (pow_nonneg hq0 _) zero_le_one
    _ = q ^ M := one_mul _
    _ ≤ ε := hM.le

theorem IsNearIdentity.transpose {M : Matrix ι ι K} (h : IsNearIdentity M) : IsNearIdentity Mᵀ := fun i j => by
  have := h j i
  rwa [Matrix.sub_apply, Matrix.transpose_apply, ← Matrix.transpose_apply (1 : Matrix ι ι K) i j,
    Matrix.transpose_one] at *

theorem Int.of_nr {M : Matrix ι ι K} (h : IsNearIdentity M) : Int M := h.int

theorem diag_sq {ε : ι → K} (hε : ∀ i, ε i = 1 ∨ ε i = -1) : Matrix.diagonal ε * Matrix.diagonal ε = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; rcases hε i with e | e <;> simp [e]

theorem diag_int {ε : ι → K} (hε : ∀ i, ε i = 1 ∨ ε i = -1) : Int (Matrix.diagonal ε) := fun i j => by
  by_cases h : i = j
  · subst h; rcases hε i with e | e <;> simp [e]
  · simp [Matrix.diagonal_apply_ne _ h]

theorem IsNearIdentity.diag_conj {ε : ι → K} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {M : Matrix ι ι K} (h : IsNearIdentity M) :
    IsNearIdentity (Matrix.diagonal ε * M * Matrix.diagonal ε) :=
  IsNearIdentity.conj (diag_int hε) (diag_int hε) (diag_sq hε) h
end Lemmas₂

section pow
theorem hom_pow {Γ : Type} [Group Γ] {H : Subgroup Γ} {A : Type} [Monoid A] (R : Γ → A) (h1 : R 1 = 1)
    (hR : ∀ a ∈ H, ∀ b ∈ H, R (a * b) = R a * R b) {g : Γ} (hg : g ∈ H) : ∀ k : ℕ, R (g ^ k) = R g ^ k := by
  intro k
  induction k with
  | zero => simp [h1]
  | succ k ih => rw [pow_succ, hR _ (H.pow_mem hg k) _ hg, ih, pow_succ]
end pow
end ArtinGaloisProofs.SchurConjugationElimination
