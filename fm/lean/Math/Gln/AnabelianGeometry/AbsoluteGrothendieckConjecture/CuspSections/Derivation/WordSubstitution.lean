import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.SpanUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.ActionOnCoordinates
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section

section Alg
variable {K : Type} [CommRing K] {h h' : ℕ}

def der_P (a : Fin h' → List (Fin h) → K) : List (Fin h') → List (Fin h) → K
  | [] => wordSeriesOne
  | i :: u => wordSeriesMul (a i) (der_P a u)

def der_Phi (a : Fin h' → List (Fin h) → K) (x : List (Fin h') → K) : List (Fin h) → K :=
  fun w => ∑ u ∈ wordsLengthLe h' w.length, x u * der_P a u w

theorem der_P_append (a : Fin h' → List (Fin h) → K) (u v : List (Fin h')) :
    der_P a (u ++ v) = wordSeriesMul (der_P a u) (der_P a v) := by
  induction u with
  | nil => simp only [List.nil_append, der_P]; rw [wordSeriesOne_mul]
  | cons i u ih => simp only [List.cons_append, der_P, ih, wordSeriesMul_wordSeriesMul_assoc]

theorem der_P_low {a : Fin h' → List (Fin h) → K} (ha : ∀ i, a i [] = 0) :
    ∀ (u : List (Fin h')) (w : List (Fin h)), w.length < u.length → der_P a u w = 0
  | [], w, hw => by simp at hw
  | i :: u, w, hw => by
    simp only [der_P, wordSeriesMul]
    apply Finset.sum_eq_zero
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [ha]
    · rw [der_P_low ha u (List.drop k w) (by
        simp only [List.length_drop]; simp at hw hk; omega), mul_zero]

theorem der_Phi_ext {a : Fin h' → List (Fin h) → K} (ha : ∀ i, a i [] = 0) (m : ℕ)
    (z : List (Fin h') → K) (t : List (Fin h)) (ht : t.length ≤ m) :
    ∑ u ∈ wordsLengthLe h' t.length, z u * der_P a u t = ∑ u ∈ wordsLengthLe h' m, z u * der_P a u t := by
  refine Finset.sum_subset (fun u hu => ?_) (fun u _ hu => ?_)
  · rw [mem_wordsLengthLe] at hu ⊢; omega
  · rw [mem_wordsLengthLe] at hu
    rw [der_P_low ha u t (by omega), mul_zero]

theorem der_Phi_mul {a : Fin h' → List (Fin h) → K} (ha : ∀ i, a i [] = 0)
    (x y : List (Fin h') → K) :
    der_Phi a (wordSeriesMul x y) = wordSeriesMul (der_Phi a x) (der_Phi a y) := by
  funext w
  have hlow := der_P_low ha
  have hext := der_Phi_ext ha
  have hR : wordSeriesMul (der_Phi a x) (der_Phi a y) w =
      ∑ u ∈ wordsLengthLe h' w.length, ∑ v ∈ wordsLengthLe h' w.length,
        x u * y v * der_P a (u ++ v) w := by
    simp only [wordSeriesMul, der_Phi]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [hext w.length x (List.take j w) (by simp),
        hext w.length y (List.drop j w) (by simp), Finset.sum_mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [der_P_append, wordSeriesMul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hR]
  simp only [der_Phi, wordSeriesMul, Finset.sum_mul]
  rw [← sum_wordsLengthLe_take_drop w.length (fun u v => x u * y v * der_P a (u ++ v) w)
    (fun u v huv => by rw [hlow _ _ (by simpa using huv), mul_zero])]
  refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [List.take_append_drop]

theorem der_Phi_one (a : Fin h' → List (Fin h) → K) :
    der_Phi a wordSeriesOne = wordSeriesOne := by
  funext w
  simp only [der_Phi]
  rw [Finset.sum_eq_single []]
  · simp [wordSeriesOne, der_P]
  · intro u _ hu; simp [wordSeriesOne, hu]
  · intro h0; exact absurd (mem_wordsLengthLe.2 (Nat.zero_le _)) h0

theorem der_Phi_gen {a : Fin h' → List (Fin h) → K} (ha : ∀ i, a i [] = 0) (i : Fin h') :
    der_Phi a (wordSeriesOnePlusX i) = fun w => wordSeriesOne w + a i w := by
  funext w
  simp only [der_Phi]
  rcases w with _ | ⟨j, r⟩
  · rw [Finset.sum_eq_single []]
    · simp [wordSeriesOnePlusX, der_P, wordSeriesOne, ha]
    · intro u hu hu0
      rw [mem_wordsLengthLe] at hu
      exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hu)) hu0
    · intro h0; exact absurd (mem_wordsLengthLe.2 (Nat.zero_le _)) h0
  · rw [Finset.sum_eq_add_of_mem [] [i] (mem_wordsLengthLe.2 (Nat.zero_le _))
      (mem_wordsLengthLe.2 (by simp)) (by simp)]
    · simp only [wordSeriesOnePlusX, der_P, true_or, or_true, if_true, one_mul, wordSeriesMul_one]
    · intro u _ hu
      simp [wordSeriesOnePlusX, hu.1, hu.2]

theorem sum_wordsLengthLe_eq_sum_subtype (n : ℕ) (F : List (Fin h') → K) :
    ∑ u ∈ wordsLengthLe h' n, F u = ∑ u : W0 h' n, F u.1 := by
  rw [Finset.sum_subtype (wordsLengthLe h' n) (p := fun u : List (Fin h') => u.length ≤ n)
    (fun u => by simp only [mem_wordsLengthLe])]

end Alg

variable (p : ℕ) [Fact p.Prime]

theorem der_mu_one {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hM : IsMagnusSeries₂ p b μ) : μ 1 = wordSeriesOne := by
  refine wordSeriesMul_left_cancel (hM.2.1 1) ?_
  rw [← hM.2.2.1, mul_one, wordSeriesMul_one]

theorem homActsByPadicMatrix_holds : HomActsByPadicMatrix p := by
  intro V' _ _ _ _ _ _ R' b' μ' hidx hPicZeroTorsionFree hM' V _ _ R b μ hM ι hι n
  set a : Fin R' → List (Fin R) → ℤ_[p] := fun i u => μ (ι (b' i : V')) u - wordSeriesOne u with hadef
  have ha : ∀ i, a i [] = 0 := fun i => by simp [hadef, hM.2.1, wordSeriesOne]
  have h1 : der_Phi a (μ' 1) = μ 1 := by
    rw [der_mu_one p hM', der_mu_one p hM, der_Phi_one]
  let K : Subgroup (⊤ : Subgroup V') :=
    { carrier := {v | μ (ι (v : V')) = der_Phi a (μ' (v : V'))}
      mul_mem' := by
        intro u v hu hv
        simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, map_mul] at hu hv ⊢
        rw [hM.2.2.1, hM'.2.2.1, hu, hv, der_Phi_mul ha]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, map_one, h1]
      inv_mem' := by
        intro v hv
        simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv, map_inv] at hv ⊢
        refine wordSeriesMul_left_cancel (x := μ (ι (v : V'))) (hM.2.1 _) ?_
        rw [← hM.2.2.1, mul_inv_cancel, hv, ← der_Phi_mul ha, ← hM'.2.2.1, mul_inv_cancel, h1] }
  have hKc : IsClosed (K : Set (⊤ : Subgroup V')) := by
    refine isClosed_eq ?_ ?_
    · exact continuous_pi fun w => (hM.1 w).comp (hι.comp continuous_subtype_val)
    · refine continuous_pi fun w => ?_
      show Continuous fun v : (⊤ : Subgroup V') => ∑ u ∈ wordsLengthLe R' w.length,
        μ' (v : V') u * der_P a u w
      exact continuous_finsetSum _ fun u _ =>
        ((hM'.1 u).comp continuous_subtype_val).mul continuous_const
  have hgK : ∀ i, b' i ∈ K := by
    intro i
    show μ (ι (b' i : V')) = der_Phi a (μ' (b' i : V'))
    rw [hM'.2.2.2 i, der_Phi_gen ha]
    funext w
    simp only [hadef]
    ring
  have key : ∀ v : V', μ (ι v) = der_Phi a (μ' v) := fun v =>
    mem_closed_subgroup_of_contains_free_basis p hidx isOpen_univ hPicZeroTorsionFree K hKc hgK ⟨v, Subgroup.mem_top v⟩
  refine ⟨fun w w' => der_P a w'.1 w.1, fun v w => ?_⟩
  rw [key v]
  show ∑ u ∈ wordsLengthLe R' w.1.length, μ' v u * der_P a u w.1 = _
  rw [der_Phi_ext ha n _ _ w.2, sum_wordsLengthLe_eq_sum_subtype]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation
