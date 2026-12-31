import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.PrincipalUnitLogarithms
namespace AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem asc_of (hp : p ≠ 2) (hGR : GroupElementLinearTermRules p) (hPU : GroupRingSubstitutionRules p) (hL : IntegralLogarithmRules p) : FourthAuxiliaryStatement p := by
  intro ν J O _ hJ hO hJO
  have uJ : isOrderTwoUnitLog J _ := ⟨((two_le_order_sub_one_iff hGR).1 hJ).1, ((two_le_order_sub_one_iff hGR).1 hJ).2, hJO.1⟩
  have uO : isOrderTwoUnitLog O _ := ⟨((two_le_order_sub_one_iff hGR).1 hO).1, ((two_le_order_sub_one_iff hGR).1 hO).2, hJO.2⟩
  refine isOrderTwoUnitLog_inj hp hL
    (isOrderTwoUnitLog_mul hp hGR hL (isOrderTwoUnitLog_mul hp hGR hL (isOrderTwoUnitLog_push hp hPU hL _ uJ) (isOrderTwoUnitLog_push hp hPU hL _ uJ))
      (isOrderTwoUnitLog_push hp hPU hL _ uO))
    (isOrderTwoUnitLog_mul hp hGR hL (isOrderTwoUnitLog_mul hp hGR hL (isOrderTwoUnitLog_push hp hPU hL _ uJ) (isOrderTwoUnitLog_push hp hPU hL _ uJ))
      (isOrderTwoUnitLog_push hp hPU hL _ uO)) ?_
  simp only [push_pair_three_term_sum hPU, push_add_push_neg_one hPU]
  have e1 : (![1, 0, 0] + ![0, 1, 0] : Fin 3 → ℤ_[p]) = ![1, 1, 0] := by
    funext i; fin_cases i <;> simp
  have e2 : (![1, 1, 0] + ![0, 0, 1] : Fin 3 → ℤ_[p]) = ![1, 1, 1] := by
    funext i; fin_cases i <;> simp
  have e3 : (![0, 1, 0] + ![0, 0, 1] : Fin 3 → ℤ_[p]) = ![0, 1, 1] := by
    funext i; fin_cases i <;> simp
  have e4 : (![1, 0, 0] + ![0, 1, 1] : Fin 3 → ℤ_[p]) = ![1, 1, 1] := by
    funext i; fin_cases i <;> simp
  rw [e1, e2, e3, e4]
  abel

theorem telescoping_partial_sums_identity {M V : Type} [AddCommGroup M] [AddCommGroup V] (N : V → M) (X : ℕ → V) (k : ℕ) :
    ∑ i ∈ Finset.Ico 1 (k + 2), (N (∑ j ∈ Finset.range i, X j) + N (X i) + N (-(∑ j ∈ Finset.range i, X j + X i))) =
      ∑ i ∈ Finset.range (k + 2), N (X i) + N (-(∑ j ∈ Finset.range (k + 2), X j)) +
        ∑ i ∈ Finset.Ico 2 (k + 2), (N (∑ j ∈ Finset.range i, X j) + N (-(∑ j ∈ Finset.range i, X j))) := by
  induction k with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
    rw [show k + 1 + 2 = k + 2 + 1 from rfl, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 2), ih,
      Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 2), Finset.sum_range_succ _ (k + 2), Finset.sum_range_succ X (k + 2)]
    abel

theorem sum_filter_fin_eq_sum_Ico {M : Type} [AddCommMonoid M] {n : ℕ} (a b : ℕ) (hb : b ≤ n) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ i, P i ↔ a ≤ i.val ∧ i.val < b) (G : ℕ → M) :
    ∑ i ∈ Finset.univ.filter P, G i.val = ∑ i ∈ Finset.Ico a b, G i := by
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simpa [hP] using hi
  · intro i _ j _ e
    exact Fin.ext e
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact ⟨⟨i, by omega⟩, by simpa [hP] using hi, rfl⟩
  · intro i _
    rfl

theorem telescoping_sum_partialSums_eq {M : Type} [AddCommGroup M] {h n : ℕ} (hn : 3 ≤ n) (N : (Fin h → ℤ_[p]) → M)
    (x : Fin n → Fin h → ℤ_[p]) (hx : ∑ e, x e = 0) :
    ∑ e, N (x e) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => 2 ≤ i.val ∧ i.val + 1 < n),
        (N (ps p x i) + N (-ps p x i)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val + 1 < n),
        (N (ps p x i) + N (x i) + N (-(ps p x i + x i))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let X : ℕ → Fin h → ℤ_[p] := fun i => if hi : i < k + 3 then x ⟨i, hi⟩ else 0
  have hX : ∀ i : Fin (k + 3), x i = X i.val := fun i => by simp [X, i.2]
  have hps : ∀ i : Fin (k + 3), ps p x i = ∑ j ∈ Finset.range i.val, X j := fun i => by
    unfold ps
    simp only [hX]
    rw [sum_filter_fin_eq_sum_Ico 0 i.val i.2.le (fun j => j < i) (fun j => ⟨fun hj => ⟨Nat.zero_le _, hj⟩, fun hj => hj.2⟩) X, Finset.range_eq_Ico]
  have hs : X (k + 2) = -(∑ j ∈ Finset.range (k + 2), X j) := by
    simp only [hX] at hx
    rw [Fin.sum_univ_eq_sum_range X, Finset.sum_range_succ] at hx
    exact eq_neg_of_add_eq_zero_right hx
  simp only [hps]
  simp only [hX]
  rw [sum_filter_fin_eq_sum_Ico 2 (k + 2) (by omega) _ (fun j => by omega)
      (fun i => N (∑ j ∈ Finset.range i, X j) + N (-(∑ j ∈ Finset.range i, X j))),
    sum_filter_fin_eq_sum_Ico 1 (k + 2) (by omega) _ (fun j => by omega)
      (fun i => N (∑ j ∈ Finset.range i, X j) + N (X i) + N (-(∑ j ∈ Finset.range i, X j + X i))),
    telescoping_partial_sums_identity, Fin.sum_univ_eq_sum_range (fun i => N (X i)), Finset.sum_range_succ _ (k + 2), hs]

end
end AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
