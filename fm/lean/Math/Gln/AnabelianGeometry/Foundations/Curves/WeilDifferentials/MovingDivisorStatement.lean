import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.HahnSeriesEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def WeilDataMovable : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka) (Y : Finset (B.HPlace ka K)), WeilDifferentialData ka K g K0 om →
  ∃ (K0' : B.HDiv ka K) (om' : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0' om' ∧ ∀ x ∈ Y, K0' x = 0

def ExistsInverseResidueCharacter : Prop := ∀ (ka K k : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [IsAlgClosed k] [Algebra ka k]
  (z a₀ : B.HPlace ka K) (θ : K →+* HahnSeries ℚ k), B.IsFunField ka K → z ≠ a₀ → z.deg = 1 → a₀.deg = 1 →
  (∀ c, θ (algebraMap ka K c) = HahnSeries.C (algebraMap ka k c)) → (∀ w ∈ z.1, 0 ≤ (θ w).orderTop) →
  (∃ t : K, B.IsUnif z t ∧ θ t = HahnSeries.single 1 1) →
  ∃ χ : Ide ka K →* kˣ, IsHecke {z, a₀} χ ∧ ∀ u, IsLocU z u → (χ u : k) * (θ (ideleComponentFamily u z)).coeff 0 = 1

theorem isGenus_unique₈ {ka K : Type} [Field ka] [Field K] [Algebra ka K] {g g' : ℤ}
    (h : B.IsGenus ka K g) (h' : B.IsGenus ka K g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have h1 := (h'.1 D).2
  have h2 := (h.1 D').2
  omega

theorem ne_zero_of_isUnif₇ {ka K : Type} [Field ka] [Field K] [Algebra ka K] {V : B.HPlace ka K} {t : K}
    (ht : B.IsUnif V t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ : ∃ x : K, x ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun y _ => h y)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have h2 : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 _ h2
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at h3
  exact inv_ne_zero hx0 h3

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
