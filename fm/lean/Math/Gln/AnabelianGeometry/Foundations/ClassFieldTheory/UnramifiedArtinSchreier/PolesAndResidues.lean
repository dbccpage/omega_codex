import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.AbstractData
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B

variable {k N : Type} [Field k] [Field N] [Algebra k N]

theorem mem_valuationSubring_of_artinSchreier_mem (W : ValuationSubring N) (p : ℕ) (hp : 2 ≤ p) (y : N) (h : y ^ p - y ∈ W) :
    y ∈ W := by
  by_contra hy
  have h1 : 1 < W.valuation y := by rw [← not_le, W.valuation_le_one_iff]; exact hy
  have h3 : W.valuation (y ^ p - y) ≤ 1 := (W.valuation_le_one_iff _).2 h
  have h2 : W.valuation (y ^ p) ≤ max (W.valuation (y ^ p - y)) (W.valuation y) := by
    have := W.valuation.map_add (y ^ p - y) y
    simpa using this
  have h4 : W.valuation (y ^ p) ≤ W.valuation y := h2.trans (max_le (h3.trans h1.le) le_rfl)
  have h5 : W.valuation y < W.valuation y ^ p := lt_self_pow₀ h1 (by omega)
  rw [map_pow] at h4
  exact absurd h4 (not_le.2 h5)

theorem mem_valuationSubring_of_artinSchreier_lt_one (W : ValuationSubring N) (p : ℕ) (hp : 2 ≤ p) (y : N)
    (h : W.valuation (y ^ p - y) < 1) : y ∈ W :=
  mem_valuationSubring_of_artinSchreier_mem W p hp y ((W.valuation_le_one_iff _).1 h.le)

theorem exists_valuation_sub_const_lt_one_of_deg_one (x0 : HPlace k N) (hdeg : x0.deg = 1) (z : N) (hz : z ∈ x0.1) :
    ∃ c : k, x0.1.valuation (z - algebraMap k N c) < 1 := by
  letI := PlaceResidueAlgebra x0
  have hf : Module.finrank k (IsLocalRing.ResidueField x0.1) = 1 := by
    rw [← finrank_place_residueField_eq_deg x0]; exact hdeg
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : IsLocalRing.ResidueField x0.1)
    one_ne_zero).1 hf (IsLocalRing.residue x0.1 ⟨z, hz⟩)
  refine ⟨c, ?_⟩
  have e : IsLocalRing.residue x0.1 (⟨z, hz⟩ - BaseToValuationRing x0 c) = 0 := by
    rw [map_sub, ← hc, Algebra.smul_def, mul_one]
    exact sub_self _
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at e
  exact e

end FunctionFieldLFunctionRoots
end G
end PadicSections
