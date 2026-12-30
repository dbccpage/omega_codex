import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem all_sections_of_dualisingSheafSections : DualisingSheafSections → ReductionCombinedStatement := by
  intro hG k _ _ _ X n z f hf hC hS he hn hz hj
  obtain ⟨-, -, h3, h4, -⟩ := hG k X
  have key : ∀ w : X.Pt, f w.1 ≠ 0 → NodalCurve.NodalVanishesAt f w → w ∈ Set.range z := by
    intro w hw hZ
    by_contra hn'
    let T : Finset X.Pt := insert w (Finset.univ.image z)
    have hT : ∀ u ∈ T, f u.1 ≠ 0 ∧ 0 < NodalCurve.lo f u := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨hw, hZ.resolve_left hw⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨(hj j).1, (hj j).2.1.resolve_left (hj j).1⟩
    have hc : T.card = n + 1 := by
      rw [Finset.card_insert_of_notMem (by simpa using hn'), Finset.card_image_of_injective _ hz]
      simp
    have hv : ∀ v : X.V, ((T.filter fun u => u.1 = v).card : ℤ) ≤ X.G.dg v := by
      intro v
      by_cases h0 : f v = 0
      · rw [Finset.filter_false_of_mem]
        · simpa using hS v
        · rintro u hu rfl
          exact (hT u hu).1 h0
      rw [← h4 f v h0]
      have hfin : (Function.support fun P : (X.C v).FunctionFieldPlace => NodalCurve.lo f ⟨v, P⟩).Finite := by
        refine ((finite_support_ordw (k := k) (f v)).union
          ((Set.finite_range X.nd).preimage (sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) (i := v)).injOn)).subset fun P hP => ?_
        by_contra h
        simp only [Set.mem_union, not_or, Function.mem_support, not_not, Set.mem_preimage] at h
        apply hP
        simp only [NodalCurve.lo]
        rw [if_neg h.2, h.1, add_zero]
      rw [finsum_eq_sum _ hfin]
      calc ((T.filter fun u => u.1 = v).card : ℤ) ≤ ((hfin.toFinset.image (Sigma.mk v) : Finset X.Pt).card : ℤ) := by
            refine Int.ofNat_le.mpr (Finset.card_le_card ?_)
            rintro ⟨v', P⟩ hu
            obtain ⟨hu', e⟩ := Finset.mem_filter.mp hu
            obtain rfl : v' = v := e
            exact Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr (hT _ hu').2.ne')
        _ ≤ (hfin.toFinset.card : ℤ) := Int.ofNat_le.mpr Finset.card_image_le
        _ = ∑ P ∈ hfin.toFinset, (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun P hP => by
            have h1 : NodalCurve.lo f ⟨v, P⟩ ≠ 0 := hfin.mem_toFinset.mp hP
            have h2 : 0 ≤ NodalCurve.lo f ⟨v, P⟩ := (hf.1 ⟨v, P⟩).resolve_left h0
            omega
    have h5 : T.card = ∑ v : X.V, (T.filter fun u => u.1 = v).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    have h6 : (T.card : ℤ) ≤ X.G.eu := by
      rw [h5, Nat.cast_sum]
      exact Finset.sum_le_sum fun v _ => hv v
    omega
  intro w hw
  refine key w (hC.2 (fun v => f v ≠ 0) (fun (η : X.H) hη h0 => ?_) _ _ (hj ⟨0, hn⟩).1) hw
  have h1 : NodalCurve.re f (X.ι η) = 0 := (h3 f hf _).mp (Or.inl h0)
  rw [hf.2, neg_eq_zero] at h1
  obtain ⟨j, hj'⟩ := key _ hη ((h3 f hf η).mpr h1)
  exact (hj j).2.2 ⟨η, hj'.symm⟩
end ProPGrothendieck.NodalCurveReduction
