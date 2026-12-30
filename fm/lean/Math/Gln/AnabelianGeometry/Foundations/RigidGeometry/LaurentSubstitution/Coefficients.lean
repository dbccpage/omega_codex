import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
section O6SbA
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem laurentCoeff_injective₂ {x y : K} (h : L.co x = L.co y) : x = y := by
  have h0 : L.co (x - y) = 0 := by rw [map_sub, h, sub_self]
  have : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by rw [h0]; simp)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem laurentCoeff_of₂ (f : LaurentCoefficientFamily r S) (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) (ht : ∀ j, Tendsto (f j) atBot (𝓝 0)) :
    L.co (L.of f) = f := by
  have hx : ∃ x, L.co x = f := (L.rg f).2 ⟨hb, ht⟩
  exact epsilon_spec hx

theorem norm_laurentCoeff_le₂ (x : K) (j : Fin (r + 1)) (i : ℤ) : ‖L.co x j i‖ ≤ ‖x‖ :=
  (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i

theorem norm_le_of_laurentCoeff_le {x : K} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ j i, ‖L.co x j i‖ ≤ ρ) : ‖x‖ ≤ ρ :=
  (L.nr x ρ hρ).2 h

theorem tendsto_laurentCoeff_atBot₂ (x : K) (j : Fin (r + 1)) : Tendsto (L.co x j) atBot (𝓝 0) :=
  ((L.rg (L.co x)).1 ⟨x, rfl⟩).2 j

theorem laurentCoeff_const (s : S) (j : Fin (r + 1)) (i : ℤ) : L.co (L.c s) j i = if i = 0 then s else 0 := L.cs s j i

theorem laurentCoeff_one₂ (j : Fin (r + 1)) (i : ℤ) : L.co 1 j i = if i = 0 then 1 else 0 := by
  rw [← map_one L.c, L.cs]

theorem co_mul_fin {x : K} (y : K) (j : Fin (r + 1)) (s : Finset ℤ) (hs : ∀ i ∉ s, L.co x j i = 0) (n : ℤ) :
    L.co (x * y) j n = ∑ i ∈ s, L.co x j i * L.co y j (n - i) := by
  have h1 := L.mu x y j n
  have h2 : HasSum (fun i => L.co x j i * L.co y j (n - i)) (∑ i ∈ s, L.co x j i * L.co y j (n - i)) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => by rw [hs i hi, zero_mul])
  haveI : T2Space S := inferInstance
  exact h1.unique h2

theorem exists_bound_of_laurentCoeff_eq (f : LaurentCoefficientFamily r S) (x : K) (h : L.co x = f) : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M :=
  ⟨‖x‖, fun j i => h ▸ norm_laurentCoeff_le₂ L x j i⟩

end O6SbA
end PadicSections.G.LocalCurveModels
