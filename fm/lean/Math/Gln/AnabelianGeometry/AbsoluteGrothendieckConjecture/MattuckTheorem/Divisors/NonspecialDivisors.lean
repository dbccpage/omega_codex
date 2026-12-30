import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}

def finsetPlaceDivisor (S : Finset (Place k X.F)) : Dv k X.F := ∑ P ∈ S, Finsupp.single P (1 : ℤ)

open Classical in
theorem finsetPlaceDivisor_apply (S : Finset (Place k X.F)) (V : Place k X.F) : finsetPlaceDivisor S V = if V ∈ S then 1 else 0 := by
  unfold finsetPlaceDivisor
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem deg_finsetPlaceDivisor (S : Finset (Place k X.F)) : deg (finsetPlaceDivisor S) = S.card := by
  classical
  unfold finsetPlaceDivisor
  induction S using Finset.induction_on with
  | empty => simpa using (deg_zero (k := k) (F := X.F))
  | insert i s hi ih => rw [Finset.sum_insert hi, deg_add, deg_single, ih, Finset.card_insert_of_notMem hi]; push_cast; ring

theorem dm_lt_dm_of_le_of_mem_of_not_mem {D E : Dv k X.F} (h : D ≤ E) {f : X.F} (hf : f ∈ RiemannRochSubspace₄ E) (hn : f ∉ RiemannRochSubspace₄ D) : dm k (LL D) < dm k (LL E) := by
  have := riemannRochSpace_finiteDimensional E
  rw [dim_eq_finrank_riemannRochSpace, dim_eq_finrank_riemannRochSpace]
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (riemannRochSpace_mono₁₁ h) fun e => hn (e ▸ hf))

theorem exists_mem_not_mem_of_dm_lt_dm {D E : Dv k X.F} (h : dm k (LL D) < dm k (LL E)) : ∃ f ∈ RiemannRochSubspace₄ E, f ∉ RiemannRochSubspace₄ D := by
  have := riemannRochSpace_finiteDimensional D
  by_contra hc
  push Not at hc
  exact absurd (Submodule.finrank_mono (show RiemannRochSubspace₄ E ≤ RiemannRochSubspace₄ D from hc)) (not_le.2 h)

theorem D_erase [DecidableEq (Place k X.F)] (S : Finset (Place k X.F)) (V : Place k X.F) :
    finsetPlaceDivisor (S.erase V) ≤ finsetPlaceDivisor S := fun Q => by
  rw [finsetPlaceDivisor_apply, finsetPlaceDivisor_apply]
  by_cases h : Q ∈ S.erase V
  · rw [if_pos h, if_pos (Finset.mem_of_mem_erase h)]
  · rw [if_neg h]; split_ifs <;> simp

theorem exists_subset_card_eq_dm_finsetPlaceDivisor_le_one (g m : ℕ) : ∀ S : Finset (Place k X.F), S.card = g + m → dm k (LL (finsetPlaceDivisor S)) ≤ m + 1 →
    ∃ T ⊆ S, T.card = g ∧ dm k (LL (finsetPlaceDivisor T)) ≤ 1 := by
  classical
  induction m with
  | zero => exact fun S h1 h2 => ⟨S, le_rfl, h1, h2⟩
  | succ m ih =>
    intro S h1 h2
    obtain ⟨V, hV, h3⟩ : ∃ V ∈ S, dm k (LL (finsetPlaceDivisor (S.erase V))) ≤ m + 1 := by
      by_cases h : dm k (LL (0 : Dv k X.F)) < dm k (LL (finsetPlaceDivisor S))
      · obtain ⟨f, hf, hn⟩ := exists_mem_not_mem_of_dm_lt_dm h
        rw [mem_riemannRochSpace_iff₆] at hn
        push Not at hn
        obtain ⟨h0, V, hV⟩ := hn
        have h4 := ((mem_riemannRochSpace_iff₆ _ _).1 hf).resolve_left h0 V
        rw [finsetPlaceDivisor_apply] at h4
        simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero] at hV
        refine ⟨V, by by_contra hc; rw [if_neg hc] at h4; omega, ?_⟩
        have h5 := dm_lt_dm_of_le_of_mem_of_not_mem (D_erase S V) hf fun h6 => by
          have h7 := ((mem_riemannRochSpace_iff₆ _ _).1 h6).resolve_left h0 V
          rw [finsetPlaceDivisor_apply, if_neg (Finset.notMem_erase V S)] at h7
          omega
        omega
      · obtain ⟨V, hV⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
        have h4 := dim_riemannRoch_mono (D_erase S V)
        rw [dim_riemannRoch_zero] at h
        exact ⟨V, hV, by omega⟩
    obtain ⟨T, t1, t2⟩ := ih (S.erase V) (by rw [Finset.card_erase_of_mem hV]; omega) h3
    exact ⟨T, t1.trans (Finset.erase_subset V S), t2⟩

variable (X) in
theorem existsNonspecialDivisor_holds : ExistsNonspecialDivisor X := by
  intro g I hg hI
  obtain ⟨S, s1, s2⟩ := hI.exists_subset_card_eq (g + g)
  have e := eq_genus_of_isRiemannGenus hg
  have h1 := (riemann_roch_of_large_deg (D := finsetPlaceDivisor S) (by rw [deg_finsetPlaceDivisor, s2, ← e]; push_cast; omega)).2
  rw [deg_finsetPlaceDivisor, s2, ← e] at h1
  obtain ⟨T, t1, t2, t3⟩ := exists_subset_card_eq_dm_finsetPlaceDivisor_le_one g g S s2 (by push_cast at h1; omega)
  have h2 := hg.1 (finsetPlaceDivisor T)
  rw [deg_finsetPlaceDivisor, t2] at h2
  refine ⟨fun i => ((T.equivFinOfCardEq t2).symm i).1, fun i j h => (T.equivFinOfCardEq t2).symm.injective (Subtype.ext h),
    fun i => s1 (t1 ((T.equivFinOfCardEq t2).symm i).2), ?_⟩
  rw [(T.equivFinOfCardEq t2).symm.sum_comp (fun P : T => Finsupp.single P.1 (1 : ℤ)),
    Finset.sum_coe_sort T (fun P => Finsupp.single P (1 : ℤ))]
  show dm k (LL (finsetPlaceDivisor T)) = 1
  omega

end
end AbsoluteGrothendieck.CurvePlaceCharts
