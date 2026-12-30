import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.ConstantCurveClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumUnramified

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem exists_valuationSubring_mem_nonunits {k A : Type} [Field k] [Field A] [Algebra k A] {a : A}
    (hatr : Transcendental k a) :
    ∃ O : ValuationSubring A, (∀ c : k, algebraMap k A c ∈ O) ∧ a ∈ O.nonunits := by
  let R : Subring A := (Algebra.adjoin k {a}).toSubring
  let xR : R := ⟨a, Algebra.subset_adjoin rfl⟩
  have hI : Ideal.span {xR} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    exact mul_ne_one_of_transcendental hatr y y.2 (congrArg Subtype.val hy)
  obtain ⟨O, hRO, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {xR}) hI
  exact ⟨O, fun c => hRO (Subalgebra.algebraMap_mem _ c), hnon ⟨xR, Ideal.subset_span rfl, rfl⟩⟩

theorem exists_valuationSubring_comap_place_not_mem {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] (hk : IsAlgClosed k) (hL : IsFunField k L)
    (S : Set (HPlace k L)) (hS : S.Finite) :
    ∃ (O : ValuationSubring A) (z : HPlace k L), z ∉ S ∧ O.comap (algebraMap L A) = z.1 := by
  obtain ⟨x0, htr, -⟩ := hL.2.1
  have : Infinite k := IsAlgClosed.instInfinite
  have hz : ∀ c : k, ∃ z : HPlace k L, ∃ O : ValuationSubring A,
      O.comap (algebraMap L A) = z.1 ∧ z.1.valuation (x0 - algebraMap k L c) < 1 := by
    intro c
    have htc : Transcendental k (x0 - algebraMap k L c) := by
      intro h
      apply htr
      have := h.add (isAlgebraic_algebraMap (R := k) (A := L) c)
      simpa using this
    set a := algebraMap L A (x0 - algebraMap k L c)
    have hatr : Transcendental k a :=
      (transcendental_algebraMap_iff (algebraMap L A).injective).2 htc
    have ha0 : a ≠ 0 := fun h => hatr (by rw [h]; exact isAlgebraic_zero)
    obtain ⟨O, hkO, haO⟩ := exists_valuationSubring_mem_nonunits hatr
    refine ⟨⟨O.comap (algebraMap L A), fun c => ?_, fun h => ?_⟩, O, rfl, ?_⟩
    · show algebraMap L A (algebraMap k L c) ∈ O
      rw [← IsScalarTower.algebraMap_apply]; exact hkO c
    · have h1 : (x0 - algebraMap k L c)⁻¹ ∈ O.comap (algebraMap L A) := h ▸ trivial
      rw [ValuationSubring.mem_comap, map_inv₀] at h1
      exact inv_not_mem_of_mem_nonunits _ ha0 haO h1
    · show (O.comap (algebraMap L A)).valuation _ < 1
      rw [valuation_comap_lt_one_iff₉]
      exact (ValuationSubring.mem_nonunits_iff _).1 haO
  choose f O hO hv using hz
  have hinj : Function.Injective f := by
    intro c c' hcc
    by_contra hne
    have h1 := hv c
    have h2 := hv c'
    rw [hcc] at h1
    have h3 : (f c').1.valuation (algebraMap k L (c' - c)) < 1 := by
      have : algebraMap k L (c' - c) = (x0 - algebraMap k L c) - (x0 - algebraMap k L c') := by
        rw [map_sub]; ring
      rw [this]
      exact lt_of_le_of_lt ((f c').1.valuation.map_sub _ _) (max_lt h1 h2)
    rcases (valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem _ _).1 h3 with h | h
    · exact hne ((sub_eq_zero.1 ((map_eq_zero _).1 h)).symm)
    · apply h.2
      rw [← map_inv₀]
      exact (f c').2.1 _
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finite hS
  exact ⟨O c, f c, hc, hO c⟩

end G
end PadicSections
