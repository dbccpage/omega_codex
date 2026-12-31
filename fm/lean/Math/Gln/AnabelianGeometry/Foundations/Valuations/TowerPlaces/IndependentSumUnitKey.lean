import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.CompositumRepresentation
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.GaloisConjugatePlaces
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

section
variable {k A T M : Type} [Field k] [Field A] [Field T] [Field M] [Algebra k A]
  (α : A →+* M) (io : T →+* M) (κ : k →+* T) (hκ : ∀ c, α (algebraMap k A c) = io (κ c))
include hκ

theorem exists_linearIndependent_sum_eq_key {n : ℕ} (b : Fin n → A) (y : Fin n → T) :
    ∃ (m : ℕ) (e : Fin m → A) (z : Fin m → T), LinearIndependent k e ∧
      ∑ i, α (b i) * io (y i) = ∑ j, α (e j) * io (z j) := by
  set U := Submodule.span k (Set.range b)
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range b)
  set bU := Module.finBasis k U
  set c : Fin n → Fin (Module.finrank k U) → k := fun i j =>
    bU.repr ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hb : ∀ i, b i = ∑ j, c i j • (bU j : A) := fun i => by
    have := bU.sum_repr ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
    have h2 := congrArg Subtype.val this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  refine ⟨Module.finrank k U, fun j => (bU j : A), fun j => ∑ i, κ (c i j) * y i,
    bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U), ?_⟩
  calc ∑ i, α (b i) * io (y i) = ∑ i, ∑ j, α (bU j : A) * io (κ (c i j) * y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb i, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, map_mul, hκ, map_mul]
        ring
    _ = ∑ j, α (bU j : A) * io (∑ i, κ (c i j) * y i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.mul_sum]

variable {α io κ} in
theorem valuation_independent_sum_eq_one_key (V : ValuationSubring T) (hres : ∀ v ∈ V, ∃ c : k, V.valuation (v - κ c) < 1)
    (P : ValuationSubring M) (hA : ∀ a, α a ∈ P) (hPV : P.comap io = V) {m : ℕ} (e : Fin m → A)
    (he : LinearIndependent k e) (u : Fin m → T) (hu : ∀ j, u j ∈ V) (j0 : Fin m) (h1 : u j0 = 1) :
    P.valuation (∑ j, α (e j) * io (u j)) = 1 := by
  choose c hc using fun j => hres (u j) (hu j)
  set a0 : A := ∑ j, c j • e j
  have ha0 : a0 ≠ 0 := by
    intro h0
    have := (Fintype.linearIndependent_iff.1 he) c h0 j0
    have h := hc j0
    rw [h1, this, map_zero, sub_zero, map_one] at h
    exact lt_irrefl _ h
  have hα0 : α a0 = ∑ j, α (e j) * io (κ (c j)) := by
    simp only [a0, map_sum, Algebra.smul_def, map_mul, hκ]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine valuation_eq_one_of_sub_const_lt_one₃ P α hA ha0 ?_
  rw [hα0, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [← mul_sub, ← map_sub, Valuation.map_mul]
  calc P.valuation (α (e j)) * P.valuation (io (u j - κ (c j)))
      ≤ 1 * P.valuation (io (u j - κ (c j))) := by
        gcongr; exact (P.valuation_le_one_iff _).2 (hA _)
    _ < 1 := by rw [one_mul, valuation_map_lt_one_iff_of_comap_eq₃ io hPV]; exact hc j
end

end G
end PadicSections
