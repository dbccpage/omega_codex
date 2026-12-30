import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
open Matrix

open Classical in
theorem bd_c3 (H : C3_Cut) (k : ℕ) (la c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : Type) [NormedField Ψ]
    [IsUltrametricDist Ψ] (D : Ψ →+ Ψ) (A : Matrix (Fin k) (Fin k) Ψ) (q : ℕ) (ε : Fin q → Fin k → Ψ)
    (x : Fin q → Ψ) (S : Fin q → Prop) [DecidablePred S],
    (∀ a b, D (a * b) = D a * b + a * D b) → (∀ a, ‖D a‖ ≤ la * ‖a‖) → (∀ i j, ‖A i j‖ ≤ la) → (∀ j, ‖x j‖ ≤ la) →
    (∀ j i, D (ε j i) + (A *ᵥ ε j) i = x j * ε j i) → (∀ i j, S i → S j → x i = x j) →
    (∀ i j, S i → ¬ S j → x i ≠ x j) → (∀ i j, x i ≠ x j → ∀ a, c * ‖a‖ ≤ ‖D a + (x j - x i) * a‖) →
    ∀ a : Fin q → Ψ, ‖∑ j ∈ Finset.univ.filter S, a j • ε j‖ ≤ C * ‖∑ j, a j • ε j‖ := by
  choose C hC using fun q => H q la c hc
  refine ⟨∑ q ∈ Finset.range (k + 1), |C q|, by positivity, ?_⟩
  intro Ψ _ _ D A q ε x S _ hD hDl hA hx he hS hS' hl a
  obtain ⟨κ, u, hu, hsp, hli⟩ := exists_linearIndependent' Ψ ε
  have : Finite κ := Finite.of_injective u hu
  obtain ⟨q', ⟨E⟩⟩ := Finite.exists_equiv_fin κ
  set v : Fin q' → Fin q := u ∘ E.symm with hv
  have hli' : LinearIndependent Ψ (ε ∘ v) := hli.comp E.symm E.symm.injective
  have hq : q' ≤ k := by simpa using hli'.fintype_card_le_finrank
  have hm : ∀ j, ∃ f : Fin q' → Ψ, ∑ i, f i • ε (v i) = ε j := fun j => by
    have : ε j ∈ Submodule.span Ψ (Set.range (ε ∘ v)) := by
      rw [hv, ← Function.comp_assoc, E.symm.surjective.range_comp, hsp]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun Ψ).1 this
  choose f hf using hm
  have h0 : ∀ j i, x j ≠ x (v i) → f j i = 0 := fun j i hne => by
    have e : ∑ i, (D (f j i) + (x (v i) - x j) * f j i) • (ε ∘ v) i = 0 := by
      funext l
      have e1 := he j l
      have e2 : ∀ l, ε j l = ∑ i, f j i * ε (v i) l := fun l => by rw [← hf j]; simp
      have e3 : (A *ᵥ ε j) l = ∑ i, f j i * (A *ᵥ ε (v i)) l := by
        conv_lhs => rw [← hf j]
        simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
      rw [e3, e2 l, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Pi.zero_apply]
      rw [← e1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hD]; linear_combination (-f j i) * he (v i) l
    have e4 := Fintype.linearIndependent_iff.1 hli' _ e i
    have e5 := hl j (v i) hne (f j i)
    rw [e4, norm_zero] at e5
    exact norm_le_zero_iff.1 (by by_contra hh; push Not at hh; nlinarith)
  have key := hC q' Ψ k D A (ε ∘ v) (x ∘ v) (Finset.univ.filter fun i => S (v i)) hD hDl hA (fun j => hx _) hli'
    (fun j i => he _ _) (fun i hi j hj => hS _ _ (by simpa using hi) (by simpa using hj))
    (fun i hi j hj => hl _ _ (hS' _ _ (by simpa using hi) (by simpa using hj))) fun i => ∑ j, a j * f j i
  have e1 : ∑ i, (∑ j, a j * f j i) • (ε ∘ v) i = ∑ j, a j • ε j := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← hf j, Finset.smul_sum]
    simp [mul_smul]
  have e2 : ∑ i ∈ Finset.univ.filter (fun i => S (v i)), (∑ j, a j * f j i) • (ε ∘ v) i =
      ∑ j ∈ Finset.univ.filter S, a j • ε j := by
    simp only [Finset.sum_smul, Finset.sum_filter]
    have : ∀ i, (if S (v i) then ∑ j, (a j * f j i) • (ε ∘ v) i else 0) =
        ∑ j, if S j then (a j * f j i) • ε (v i) else 0 := fun i => by
      split_ifs with h
      · refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h'
        · rfl
        · rw [h0 j i (hS' _ _ h h').symm]; simp
      · refine (Finset.sum_eq_zero fun j _ => ?_).symm
        split_ifs with h'
        · rw [h0 j i (hS' _ _ h' h)]; simp
        · rfl
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · conv_rhs => rw [← hf j, Finset.smul_sum]
      simp [mul_smul]
    · simp
  rw [e1, e2] at key
  refine key.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))
  exact Finset.single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))

end AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
