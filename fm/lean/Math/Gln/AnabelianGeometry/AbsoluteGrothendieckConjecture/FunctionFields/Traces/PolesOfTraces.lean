import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces.PolesByResidues

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
open Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

open Classical in
theorem poleDetectedByTrace_holds₂ : PoleDetectedByTrace k F := by
  intro g α
  have hp : (X - C α).Monic := monic_X_sub_C α
  have hirr : Irreducible (X - C α) := irreducible_X_sub_C α
  constructor
  · rintro ⟨Q, hQ, hg⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [ordw_zero_eq_zero] at hg
      exact lt_irrefl _ hg
    have hQS : Q ∈ (finite_liesOver_thm (F := F) hp hirr).toFinset := (Set.Finite.mem_toFinset _).2 hQ
    let n : Place k F → ℤ := fun W => if W = Q then -formOrder₂ Q g - 1 else max 0 (-formOrder₂ W g)
    obtain ⟨e, he, heo⟩ := (f4 (k := k) (F := F)).2.2 (finite_liesOver_thm (F := F) hp hirr).toFinset
      (fun _ => 0) n (fun V hV => by
        have hV' := (Set.Finite.mem_toFinset _).1 hV
        exact not_liesOverInfty_of_liesOver hV')
    simp only [sub_zero] at he
    have hn0 : ∀ W, 0 ≤ n W := by
      intro W
      simp only [n]
      split_ifs <;> omega
    have hIntR : e ∈ RegularOffInfinity k F := by
      intro V hV
      by_cases hVS : V ∈ (finite_liesOver_thm (F := F) hp hirr).toFinset
      · exact (mem_iff_ord V e).2 ((he V hVS).2 ▸ hn0 V)
      · exact heo V hVS hV
    refine ⟨e, hIntR, ?_⟩
    by_contra hnd
    have h0 := res_eq_zero_of_not_dvd_thm hp hirr _ hnd
    rw [← sum_placeResidue_liesOver hp hirr] at h0
    rw [Finset.sum_eq_single Q ?_ (fun h => absurd hQS h)] at h0
    · obtain ⟨t, ht⟩ := exists_isUnif_thm Q
      have hdt := dx_ne_zero_of_uniformiser Q ht
      have heg0 : e * g ≠ 0 := mul_ne_zero (he Q hQS).1 hg0
      have hw : formOrder₂ Q (e * g) = -1 := by
        rw [ordw_mul_eq_ord_add_ordw Q (he Q hQS).1 hg0, (he Q hQS).2]
        simp only [n, if_pos rfl]
        ring
      have hhe : e * g = (e * g * t / dx k F t) * dx k F t / t := by
        field_simp [ht.1, hdt]
      have hh0 : e * g * t / dx k F t ≠ 0 := div_ne_zero (mul_ne_zero heg0 ht.1) hdt
      have hord : ord Q (e * g * t / dx k F t) = 0 := by
        rw [show e * g * t / dx k F t = e * g / dx k F t * t by ring,
          ord_mul Q (div_ne_zero heg0 hdt) ht.1, ← ordw_eq_ord_div_dx_uniformizer Q ht, hw, ord_unif Q ht]
        ring
      have hmem : e * g * t / dx k F t ∈ Q.1 := (mem_iff_ord Q _).2 (le_of_eq hord.symm)
      obtain ⟨c, hc⟩ := exists_value_thm Q hmem
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero, sub_zero, val_lt_one_iff] at hc
        rcases hc with h | h
        · exact hh0 h
        · omega
      rw [hhe, resF_mul_dlog_uniformiser Q ht hc] at h0
      exact hc0 h0
    · intro W hW hWQ
      apply dlog_resF_eq_zero_of_isRegularAt
      rw [regular_iff, ordw_mul_eq_ord_add_ordw W (he W hW).1 hg0, (he W hW).2]
      simp only [n, if_neg hWQ]
      omega
  · rintro ⟨e, he, hd⟩
    by_contra hno
    have hno' : ∀ Q : Place k F, LiesOver Q (X - C α) → 0 ≤ formOrder₂ Q g :=
      fun Q hQ => not_lt.1 (fun h => hno ⟨Q, hQ, h⟩)
    obtain ⟨j, hj⟩ := exists_res_ne_zero_of_pole α _ hd
    have htr : algebraMap k[X] (RatFunc k) ((X - C α) ^ j) * Algebra.trace (RatFunc k) F (e * g) =
        Algebra.trace (RatFunc k) F
          (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) ((X - C α) ^ j)) * (e * g)) := by
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def]
    rw [htr, ← sum_placeResidue_liesOver hp hirr] at hj
    obtain ⟨W, hW, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have hWo0 := (Set.Finite.mem_toFinset _).1 hW
    have hWo : LiesOver W (X - C α) := hWo0
    apply hne
    apply dlog_resF_eq_zero_of_isRegularAt
    rw [regular_iff, ← mul_assoc]
    have hu : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) ((X - C α) ^ j)) * e ∈ W.1 :=
      W.1.mul_mem _ _ (algebraMap_polynomial_mem_of_not_liesOverInfty (not_liesOverInfty_of_liesOver hWo) _) (he W (not_liesOverInfty_of_liesOver hWo))
    by_cases hz : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) ((X - C α) ^ j)) * e * g = 0
    · rw [hz, ordw_zero_eq_zero]
    · rw [ordw_mul_eq_ord_add_ordw W (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]
      have h1 := (mem_iff_ord W _).1 hu
      have h2 := hno' W hWo
      omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
