import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.FieldAction

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω]
  [IsScalarTower ℚ_[p] (Qb p) Ω]

theorem exists_algebraMap_eq_of_isAlgebraic_padic {z : Ω} (hz : IsAlgebraic ℚ_[p] z) : ∃ s : Qb p, algebraMap (Qb p) Ω s = z := by
  have h1 : IsIntegral (Qb p) z := (hz.tower_top (Qb p)).isIntegral
  have h2 := IsAlgClosed.degree_eq_one_of_irreducible (Qb p) (minpoly.irreducible h1)
  have h3 : (minpoly (Qb p) z).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some h2
  exact minpoly.natDegree_eq_one_iff.1 h3

theorem mem_nonunits_iff_zero_or_inv_notMem {K : Type} [Field K] (A : ValuationSubring K) (z : K) :
    z ∈ A.nonunits ↔ z = 0 ∨ z⁻¹ ∉ A := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [ValuationSubring.mem_nonunits_iff, ← A.valuation_le_one_iff, map_inv₀, not_le,
      one_lt_inv₀ (zero_lt_iff.mpr (by simpa using hz))]
    simp [hz]

theorem mem_nonunits_comap_iff₂ {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring L) (z : K) :
    z ∈ (A.comap f).nonunits ↔ f z ∈ A.nonunits := by
  rw [mem_nonunits_iff_zero_or_inv_notMem, mem_nonunits_iff_zero_or_inv_notMem, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem algebraMap_padicClosure_mem (O : ValuationSubring Ω) (hO : ∀ c : ℚ_[p], algebraMap ℚ_[p] Ω c ∈ O) (s : Qb p) :
    algebraMap (Qb p) Ω s ∈ O := by
  let φ : ℚ_[p] →+* O := (algebraMap ℚ_[p] Ω).codRestrict O hO
  have hφ : (algebraMap O Ω).comp φ = algebraMap ℚ_[p] Ω := RingHom.ext fun c ↦ rfl
  obtain ⟨f, hf, hf0⟩ := (Algebra.IsIntegral.isIntegral s : IsIntegral ℚ_[p] s).algebraMap (B := Ω)
  have h : IsIntegral O (algebraMap (Qb p) Ω s) := ⟨f.map φ, hf.map φ, by
    rw [Polynomial.eval₂_map, hφ]; exact hf0⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hw]; exact w.2

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
