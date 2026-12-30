import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.HomogeneousLifting
import Mathlib.Algebra.MvPolynomial.Division
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex

set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Analysis
open MvPolynomial Finset Function Filter Real RamanujanBound
variable {σ ι κ ν : Type} [DecidableEq ι] [LinearOrder κ] [Fintype κ] [Fintype ν] {b : σ → ι} {x : κ → σ} {m : ℕ} {R : ℝ} {i : ι} {e : ν → ι → ℚ} {g : ι → ℚ}

variable (x m) in
abbrev kos {M : Type} [AddCommGroup M] [Module (MvPolynomial σ ℂ) M] := Koszul.d (M := M) fun j => (X (x j) ^ m : MvPolynomial σ ℂ)

theorem kos_divide (inj : Injective x) {c : Finset κ → MvPolynomial σ ℂ} (z : kos x m c = 0) (j U) :
    c U - kos x m (fun U => (Koszul.contract j c U).divMonomial (.single (x j) m)) U = if j ∈ U then (c U).modMonomial (.single (x j) m) else 0 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : MvPolynomial σ ℂ →+ _, ∀ f, divMonomial f (.single (x j) m) = D f := ⟨.mk' _ (add_divMonomial · · _), fun _ => rfl⟩
  split_ifs with h
  · rw [eq_sub_of_add_eq (modMonomial_add_divMonomial (c U) _), Koszul.d_apply, sum_eq_single_of_mem j h fun i _ n => by simp [Koszul.contract, h, n.symm]]
    simp only [hD, Koszul.contract, notMem_erase, ite_false, insert_erase h, Koszul.sign_erase j h, lt_irrefl, map_zsmul]
    rw [smul_comm, smul_smul, Koszul.sign_mul_self, one_smul, X_pow_eq_monomial, smul_eq_mul]
  · have := congr(divMonomial $(Koszul.d_contract (fun j => (X (x j) ^ m : MvPolynomial σ ℂ)) j c U) (.single (x j) m))
    rw [X_pow_eq_monomial (n := x j), smul_eq_mul, divMonomial_monomial_mul, z, show Koszul.contract j 0 U = (0 : MvPolynomial σ ℂ) by simp [Koszul.contract], add_zero] at this
    rw [sub_eq_zero, ← this, hD, Koszul.d_apply, map_sum]
    refine sum_congr rfl fun i k => ?_
    have n : x i ≠ x j := inj.ne (ne_of_mem_of_not_mem k h)
    rw [map_zsmul, ← hD]; congr 1; ext α
    simp only [X_pow_eq_monomial, smul_eq_mul, coeff_divMonomial, coeff_monomial_mul']
    exact if_ctx_congr (by simp [n]) (fun l => by rw [add_tsub_assoc_of_le l]) fun _ => rfl

theorem exists_contraction (inj : Injective x) {c : Finset κ → MvPolynomial σ ℂ} (z : kos x m c = 0) (le : ∀ U, total 1 (c U) ≤ R)
    (top : ∀ α ∈ (c univ).support, ∃ j, m ≤ α (x j)) : ∃ y, kos x m y = c ∧ ∀ U, total 1 (y U) ≤ Fintype.card κ * R := by
  classical
  suffices ∀ S : Finset κ, ∃ y, (∀ U, total 1 (y U) ≤ #S * R) ∧ ∀ U, ∀ α ∈ (c U - kos x m y U).support,
      (c U - kos x m y U).coeff α = (c U).coeff α ∧ ∀ j ∈ S, j ∈ U ∧ α (x j) < m from
    (this univ).imp fun y h => ⟨funext fun U => .symm <| sub_eq_zero.1 <| support_eq_empty.1 <| eq_empty_of_forall_notMem fun α k => by
      obtain ⟨e, h⟩ := h.2 U α k
      obtain rfl : U = univ := eq_univ_of_forall (by simp_all)
      obtain ⟨j, l⟩ := top α (by rwa [mem_support_iff, ← e, ← mem_support_iff])
      exact l.not_gt (h j (mem_univ j)).2, h.1⟩
  intro S
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons j S _ ih =>
    obtain ⟨y, l, h⟩ := ih
    refine ⟨y + fun U => (Koszul.contract j (c - kos x m y) U).divMonomial (.single (x j) m), fun U => ?_, fun U α => ?_⟩
    · rw [card_cons, Nat.cast_succ, add_one_mul]
      refine (map_add_le_add ..).trans (add_le_add (l U) ((total_le_of_coeff _ fun _ _ => coeff_divMonomial ..).trans (le_trans ?_ (le (insert j U)))))
      refine le_trans ?_ (total_le_of_coeff 0 fun α k => (h _ α k).1.trans (by rw [zero_add]))
      obtain e | e := mul_self_eq_one_iff.1 (Koszul.sign_mul_self j U) <;> by_cases k : j ∈ U <;> simp [-neg_sub, Koszul.contract, e, k]
    · rw [map_add, Pi.add_apply, ← sub_sub, ← Pi.sub_apply c, kos_divide inj (by simp [z]), Pi.sub_apply, mem_support_iff]
      split_ifs with k
      · by_cases l : .single (x j) m ≤ α
        · simp [coeff_modMonomial_of_le _ l]
        · rw [coeff_modMonomial_of_not_le _ l, forall_mem_cons]
          exact fun n => (h U α (mem_support_iff.2 n)).imp_right fun h => ⟨⟨k, by simpa using l⟩, h⟩
      · simp

variable (b e m i g) in
def pieces (c : Finset κ → ν → MvPolynomial σ ℂ) (U : Finset κ) := piece b e (g + (#U * m) • Pi.single i 1) (c U)

theorem pieces_pieces (c : Finset κ → _) : pieces b m i e g (pieces b m i e g c) = pieces b m i e g c := by
  classical exact funext (by simp [pieces, piece_piece])

theorem pieces_kos (h : ∀ j, b (x j) = i) (c) : pieces b m i e g (kos x m c) = kos x m (pieces b m i e g c) := funext fun U => by
  rw [pieces, Koszul.d_apply, map_sum]
  refine sum_congr rfl fun j k => ?_
  rw [map_zsmul, piece_smul ((isWeightedHomogeneous_X ℂ (wt b) (x j)).pow m), pieces, ← card_erase_add_one k, wt, h, add_one_mul, add_smul, ← add_assoc, add_sub_cancel_right]

theorem size_smul_le (f : MvPolynomial σ ℂ) (y : ν → _) : size 1 (f • y) ≤ total 1 f * size (σ := σ) 1 y :=
  bd_total zero_le_one (fun i => .sum (fun _ => (total_bd zero_le_one i).comp _) _) f y

theorem size_kos_le {c : Finset κ → ν → MvPolynomial σ ℂ} (l : ∀ U, size 1 (c U) ≤ R) (U) : size 1 (kos x m c U) ≤ Fintype.card κ * R := by
  have R0 := (apply_nonneg ..).trans (l U)
  grw [← card_le_univ U, ← nsmul_eq_mul, Koszul.d_apply, map_sum_le]
  refine sum_le_card_nsmul _ _ _ fun j _ => le_trans ?_ (l (U.erase j))
  obtain e | e := mul_self_eq_one_iff.1 (Koszul.sign_mul_self j U) <;> simpa [e, X_pow_eq_monomial, total_monomial] using size_smul_le (X (x j) ^ m) (c (U.erase j))

theorem exists_size_le {ν' : Type} [Fintype ν'] (Φ : (ν' → MvPolynomial σ ℂ) →ₗ[MvPolynomial σ ℂ] ν → MvPolynomial σ ℂ) : ∃ C, ∀ y, size 1 (Φ y) ≤ C * size 1 y := by
  classical
  refine (Finite.exists_le fun k => size 1 (Φ (Pi.single k 1))).imp fun C h y => ?_
  nth_rw 1 [pi_eq_sum_univ' y]
  grw [map_sum, map_sum_le, size_apply, mul_sum]
  exact sum_le_sum fun k _ => by grw [map_smul, size_smul_le, h, mul_comm]

theorem exists_coboundary [Fintype ι] {d} {b : Fin d → ι} {x : κ → Fin d} (inj : Injective x) (hx : ∀ s, b s = i ↔ s ∈ Set.range x) {M} (h : IsGraded b e M) (k : ℕ) :
    ∃ g₀, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) g R c, g₀ ≤ g i → ∑ i, g i + Fintype.card κ * m ≤ (n : ℚ) → pieces b m i e g c = c → (∀ U, #U + k ≤ Fintype.card κ → c U = 0) →
      (∀ U, kos x m c U ∈ M) → (∀ U, size 1 (c U) ≤ R) → ∃ y, pieces b m i e g y = y ∧ ∀ U, c U - kos x m y U ∈ M ∧ size 1 (y U) ≤ exp (ε * n) * R := by
  classical
  have block j := (hx _).2 ⟨j, rfl⟩
  induction k generalizing ν with
  | zero =>
    exact ⟨0, fun _ _ => .of_forall fun _ _ _ _ _ _ _ _ z _ l => ⟨0, funext (by simp [pieces]), fun U =>
      by simpa [z U (card_le_univ U), exp_pos] using l U⟩⟩
  | succ k ih =>
    obtain ⟨ν', _, e', Φ, comm, rfl⟩ := h.cover
    obtain ⟨g₀, ih⟩ := ih (isGraded_ker comm)
    obtain ⟨g₁, big⟩ := Finite.exists_le (e · i + 1)
    obtain ⟨C, hC⟩ := exists_size_le Φ
    refine ⟨max g₀ g₁, fun ε p => ?_⟩
    have p : 0 < ε / 6 := by positivity
    filter_upwards [ih _ p, exists_lift comm p, eventually_le_exp (max (max (Fintype.card κ) C) (max 2 (Fintype.card ν * Fintype.card κ))) 0 p]
      with n ih lift large m g R c high low hom zero mem le
    rw [show exp (ε * n) = exp (ε / 6 * n) ^ 6 by rw [← exp_nat_mul]; ring_nf]
    generalize exp (ε / 6 * n) = E at ih lift large
    simp only [pow_zero, mul_one, max_le_iff] at large high
    obtain ⟨⟨l₁, l₂⟩, l₃, l₄⟩ := large
    have R0 := (apply_nonneg ..).trans (le ∅)
    have E1 : 1 ≤ E := by linarith
    choose c' hom' lifts zero' le' using fun U => lift (g + (#U * m) • Pi.single i 1) (by grw [← low, ← card_le_univ U]; simp [sum_add_distrib, ← mul_sum])
      _ (mem U) (congrFun ((pieces_kos block c).trans (congrArg _ hom)) U)
    have map y U : Φ (kos x m y U) = kos x m (Φ ∘ y) U := (congrFun (Koszul.d_comp ..) U).symm
    obtain ⟨y', hy, h⟩ := ih m g (E * (E * R)) c' high.1 low (funext hom')
      (fun U l => zero' U (sum_eq_zero fun j k => by simp [zero (U.erase j) (by linarith [card_erase_add_one k])]))
      (by simp [map, show Φ ∘ c' = _ from funext lifts]) fun U => by grw [le', size_kos_le le, l₁]
    have hz : pieces b m i e g (c - Φ ∘ y') = c - Φ ∘ y' := funext fun U => (map_sub ..).trans congr($hom U - $((comm ..).symm.trans congr(Φ ($hy U))))
    have zz : kos x m (c - Φ ∘ y') = 0 := funext fun U => by simpa [lifts, map] using (h U).1
    have proj (y : Finset κ → ν → MvPolynomial (Fin d) ℂ) k : kos x m (y · k) = (kos x m y · k) := funext fun _ => by simp [Koszul.d_apply, mul_left_comm]
    choose y dy ly using fun k => exists_contraction (m := m) (c := ((c - Φ ∘ y') · k)) (R := E ^ 5 * R) inj (by rw [proj, zz]; rfl)
      (fun U => (single_le_sum (f := (total 1 <| (c U - Φ (y' U)) ·)) (by simp) (mem_univ k)).trans <| by
        grw [← size_apply, map_sub_le_add, le, hC, l₂, (h U).2]
        nlinarith [show 1 * R ≤ E ^ 4 * R by gcongr; exact one_le_pow₀ E1]) fun α s => by
        have := congrFun (weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 (show α ∈ (pieces b m i e g _ univ k).support by rwa [hz]))) i
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply,
          ← Fintype.sum_of_injective x inj (fun j => (α (x j) : ℚ)) _ (fun s n => by simp [wt, mt (hx s).1 n]) (by simp [wt, block])] at this
        by_contra! n
        have l := sum_le_card_nsmul univ (fun j => (α (x j) : ℚ)) m fun j _ => mod_cast (n j).le
        simp at this l; linarith [big k]
    refine ⟨pieces b m i e g (swap y), pieces_pieces _, fun U => ⟨?_, size_piece_le.trans ?_⟩⟩
    · rw [← pieces_kos block, show kos x m (swap y) = c - Φ ∘ y' from funext₂ fun U k => congrFun ((proj (swap y) k).symm.trans (dy k)) U, hz]; simp
    · grw [size_apply, sum_le_card_nsmul _ _ _ fun k _ => ly k U, card_univ, nsmul_eq_mul, ← mul_assoc, l₄]; exact le_of_eq (by ring)

end Arakelov.Analysis
