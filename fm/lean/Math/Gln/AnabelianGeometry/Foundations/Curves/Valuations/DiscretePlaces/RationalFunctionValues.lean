import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.DiscretePlaces.PolynomialValues

noncomputable section

universe u

namespace PadicSections
namespace V

open B

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL]

theorem degreeOnePlaceValue_adjoin (P : HPlace L FL) {t : FL} (ht0 : t ≠ 0) (ht1 : P.1.valuation t < 1)
    {c : FL} (hc : c ∈ IntermediateField.adjoin L ({t} : Set FL)) (hc0 : c ≠ 0) :
    ∃ k : ℤ, P.1.valuation c = P.1.valuation t ^ k := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hr hs
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hr
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 hs
  have hs0 : Polynomial.aeval t q ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr0 : Polynomial.aeval t p ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hp0 : p ≠ 0 := fun h => hr0 (by rw [h, map_zero])
  have hq0 : q ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  obtain ⟨a, ha⟩ := exists_valuation_aeval_eq_pow₄ P ht1 _ p le_rfl hp0
  obtain ⟨b, hb⟩ := exists_valuation_aeval_eq_pow₄ P ht1 _ q le_rfl hq0
  have hv0 : P.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [map_div₀, ha, hb, zpow_sub₀ hv0, zpow_natCast, zpow_natCast]

theorem degreeOnePlaceValue_res (P : HPlace L FL) (hP : P.deg = 1) {f : FL} (hf : f ∈ P.1) :
    ∃ a : L, P.1.valuation (f - algebraMap L FL a) < 1 := by
  have hP' : Module.finrank L (P.ring ⧸ (P.max).comap P.ring.subtype) = 1 := hP
  have hone : (Submodule.Quotient.mk (⟨1, P.1.one_mem⟩ : P.ring) :
      P.ring ⧸ (P.max).comap P.ring.subtype) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    change P.1.valuation 1 < 1 at h
    rw [map_one] at h
    exact lt_irrefl _ h
  obtain ⟨c, hcf⟩ := (finrank_eq_one_iff_of_nonzero' _ hone).1 hP'
    (Submodule.Quotient.mk (⟨f, hf⟩ : P.ring))
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hcf
  change P.1.valuation (c • (1 : FL) - f) < 1 at hcf
  refine ⟨c, ?_⟩
  rw [Valuation.map_sub_swap, Algebra.algebraMap_eq_smul_one]
  exact hcf

theorem degreeOnePlaceValue_fd (K' : IntermediateField L FL) (hfg : (⊤ : IntermediateField L FL).FG)
    (halg : Algebra.IsAlgebraic K' FL) : FiniteDimensional K' FL := by
  obtain ⟨s, hs⟩ := hfg
  have hle : IntermediateField.adjoin L (s : Set FL) ≤
      (IntermediateField.adjoin K' (s : Set FL)).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    exact IntermediateField.subset_adjoin K' _ hz
  have htop : IntermediateField.adjoin K' (s : Set FL) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    have hy : y ∈ IntermediateField.adjoin L (s : Set FL) := by rw [hs]; trivial
    exact hle hy
  have hfd : FiniteDimensional K' (IntermediateField.adjoin K' (s : Set FL)) :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => (halg.isAlgebraic y).isIntegral)
  rw [htop] at hfd
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv

theorem degreeOnePlaceValue_choose (hfun : IsFunField L FL) (P : HPlace L FL) (hP : P.deg = 1) :
    ∃ t : FL, t ≠ 0 ∧ P.1.valuation t < 1 ∧
      FiniteDimensional (IntermediateField.adjoin L ({t} : Set FL)) FL := by
  obtain ⟨hfg, ⟨x, hxtr, halg⟩, -⟩ := hfun
  have hx0 : x ≠ 0 := fun h => hxtr (h ▸ isAlgebraic_zero)
  obtain ⟨t, ht0, ht1, hK⟩ : ∃ t : FL, t ≠ 0 ∧ P.1.valuation t < 1 ∧
      IntermediateField.adjoin L ({t} : Set FL) = IntermediateField.adjoin L ({x} : Set FL) := by
    by_cases hxP : x ∈ P.1
    · obtain ⟨a, ha⟩ := degreeOnePlaceValue_res P hP hxP
      refine ⟨x - algebraMap L FL a, ?_, ha, ?_⟩
      · intro h
        apply hxtr
        rw [sub_eq_zero] at h
        rw [h]
        exact isAlgebraic_algebraMap a
      · apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          exact sub_mem (IntermediateField.subset_adjoin L _ rfl)
            (IntermediateField.algebraMap_mem _ a)
        · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          have := add_mem (IntermediateField.subset_adjoin L ({x - algebraMap L FL a} : Set FL) rfl)
            (IntermediateField.algebraMap_mem (IntermediateField.adjoin L
              ({x - algebraMap L FL a} : Set FL)) a)
          rwa [sub_add_cancel] at this
    · refine ⟨x⁻¹, inv_ne_zero hx0, ?_, ?_⟩
      · have h : ¬ P.1.valuation x ≤ 1 := fun h => hxP ((P.1.valuation_le_one_iff x).1 h)
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (lt_of_not_ge h)
      · apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          exact inv_mem (IntermediateField.subset_adjoin L _ rfl)
        · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          have := inv_mem (IntermediateField.subset_adjoin L ({x⁻¹} : Set FL) rfl)
          rwa [inv_inv] at this
  have halg' : Algebra.IsAlgebraic (IntermediateField.adjoin L ({t} : Set FL)) FL := by
    rw [hK]; exact halg
  exact ⟨t, ht0, ht1, degreeOnePlaceValue_fd _ hfg halg'⟩

end V
end PadicSections
