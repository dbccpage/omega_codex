import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable {K : Type} [Field K] {O : Type} [CommRing O] [IsDedekindDomain O] (f : O →+* K)

theorem le_of_valuationCentre_eq (hf : Function.Injective f) (hfrac : ∀ x : K, ∃ b c : O, c ≠ 0 ∧ x = f b / f c)
    (v w : ValuationSubring K) (hv : ∀ o, f o ∈ v) (hw : ∀ o, f o ∈ w)
    (hPeq : ValuationCentre f v hv = ValuationCentre f w hw) (hP : ValuationCentre f v hv ≠ ⊥) : v ≤ w := by
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_div_notMem_valuationCentre f hf hfrac v hv hP x hx
  rw [hPeq] at hs
  have hs1 : w.valuation (f s) = 1 := by
    refine le_antisymm ((w.valuation_le_one_iff _).2 (hw s)) (not_lt.1 fun hlt => hs ?_)
    exact (mem_valuationCentre_iff f w hw s).2 hlt
  rw [← w.valuation_le_one_iff, map_div₀, hs1, div_one, w.valuation_le_one_iff]
  exact hw a

theorem finite_valuationSubring_valuation_lt_one (hf : Function.Injective f) (hfrac : ∀ x : K, ∃ b c : O, c ≠ 0 ∧ x = f b / f c)
    (t0 : O) (ht0 : t0 ≠ 0) :
    {v : ValuationSubring K | (∀ o, f o ∈ v) ∧ v.valuation (f t0) < 1}.Finite := by
  classical
  let g : ValuationSubring K → Ideal O := fun v => if h : ∀ o, f o ∈ v then ValuationCentre f v h else ⊥
  have hg : ∀ v (h : ∀ o, f o ∈ v), g v = ValuationCentre f v h := fun v h => by simp only [g, dif_pos h]
  have hne : ∀ v (h : (∀ o, f o ∈ v) ∧ v.valuation (f t0) < 1), ValuationCentre f v h.1 ≠ ⊥ := by
    intro v h hb
    have : t0 ∈ ValuationCentre f v h.1 := (mem_valuationCentre_iff f v h.1 t0).2 h.2
    rw [hb, Ideal.mem_bot] at this
    exact ht0 this
  have hfin := Ideal.finite_factors (R := O) (I := Ideal.span {t0})
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ht0)
  refine Set.Finite.of_finite_image (f := g) ((hfin.image fun Q => Q.asIdeal).subset ?_) ?_
  · rintro _ ⟨v, h, rfl⟩
    refine ⟨⟨ValuationCentre f v h.1, inferInstance, hne v h⟩, ?_, (hg v h.1).symm⟩
    show ValuationCentre f v h.1 ∣ Ideal.span {t0}
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact (mem_valuationCentre_iff f v h.1 t0).2 h.2
  · intro v h w h' he
    rw [hg v h.1, hg w h'.1] at he
    exact le_antisymm (le_of_valuationCentre_eq f hf hfrac v w h.1 h'.1 he (hne v h))
      (le_of_valuationCentre_eq f hf hfrac w v h'.1 h.1 he.symm (hne w h'))

end

end Hzk
end G
end PadicSections
