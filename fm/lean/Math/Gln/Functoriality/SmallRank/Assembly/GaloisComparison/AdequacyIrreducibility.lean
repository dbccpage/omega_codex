import Gln.Functoriality.SmallRank.GroupTheory.ResidualImage.AdjointStatement
import Gln.Functoriality.SmallRank.GroupTheory.ResidualImage.HeightFiltration
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergLocus
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
section
namespace ResidualImage
open Finset

noncomputable def LL (m : ℕ) : (Fin m → ℤ) →+ EuclideanSpace ℝ (Fin m × Fin m) where
  toFun x := WithLp.toLp 2 fun p => ((x p.1 - x p.2 : ℤ) : ℝ)
  map_zero' := by ext p; simp
  map_add' x y := by ext p; simp; ring

theorem norm_differenceVector_sq {m : ℕ} (x : Fin m → ℤ) :
    ‖LL m x‖ ^ 2 = ((∑ i, ∑ j, (x i - x j) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [LL]

theorem sum_sq_eq {m : ℕ} (x : Fin m → ℤ) :
    ∑ i, ∑ j, (x i - x j) ^ 2 = 2 * m * ∑ i, x i ^ 2 - 2 * (∑ i, x i) ^ 2 := by
  have : ∀ i j, (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * (x i * x j) := by intros; ring
  simp only [this, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    ← mul_sum, ← sum_mul, nsmul_eq_mul]
  ring

theorem norm_LL_root_sq_le {m : ℕ} (a b : Fin m) : ‖LL m (root a b)‖ ^ 2 ≤ 4 * m := by
  rw [norm_differenceVector_sq, sum_sq_eq]
  have h1 : ∑ i, root a b i = 0 := by simp [root, sum_sub_distrib]
  have h2 : ∑ i, root a b i ^ 2 ≤ 2 := by
    calc _ ≤ ∑ i, ((Pi.single a 1 : Fin m → ℤ) i + (Pi.single b 1 : Fin m → ℤ) i) := by
          apply sum_le_sum; intro i _
          simp only [root, Pi.sub_apply, Pi.single_apply]
          split_ifs <;> norm_num
      _ = 2 := by simp [sum_add_distrib]
  rw [h1]
  have : (2 * m * ∑ i, root a b i ^ 2 - 2 * 0 ^ 2 : ℤ) ≤ 4 * m := by
    nlinarith [Int.natCast_nonneg m]
  exact_mod_cast this

theorem LL_const_eq_zero {m : ℕ} (n : ℤ) : LL m (fun _ => n) = 0 := by ext p; simp [LL]

theorem norm_LL_sig {m : ℕ} (su : Bool) (x : Fin m → ℤ) : ‖LL m (weightInvolution su x)‖ = ‖LL m x‖ := by
  cases su
  · simp [weightInvolution]
  · have : ‖LL m (weightInvolution true x)‖ ^ 2 = ‖LL m x‖ ^ 2 := by
      rw [norm_differenceVector_sq, norm_differenceVector_sq, sum_sq_eq, sum_sq_eq]
      have h1 : ∑ i : Fin m, x i.rev = ∑ i, x i := Equiv.sum_comp Fin.revPerm x
      have h2 : ∑ i : Fin m, x i.rev ^ 2 = ∑ i, x i ^ 2 :=
        Equiv.sum_comp Fin.revPerm (fun i => x i ^ 2)
      simp [weightInvolution, h1, h2]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem le_norm_LL_sq_of_ne {m : ℕ} (x : Fin m → ℤ) (i0 j0 : Fin m) (h : x i0 ≠ x j0) :
    2 * ((m : ℝ) - 1) ≤ ‖LL m x‖ ^ 2 := by
  rw [norm_differenceVector_sq]
  classical
  set S := univ.filter (fun i => x i = x i0) with hS
  have hs1 : 1 ≤ S.card := card_pos.2 ⟨i0, by simp [hS]⟩
  have hs2 : 1 ≤ Sᶜ.card := card_pos.2 ⟨j0, by simp [hS, h.symm]⟩
  have hs3 : S.card + Sᶜ.card = m := by simp
  have key : ∀ i j, (if i ∈ S then (if j ∈ Sᶜ then (1 : ℤ) else 0) else 0) +
      (if i ∈ Sᶜ then (if j ∈ S then (1 : ℤ) else 0) else 0) ≤ (x i - x j) ^ 2 := by
    intro i j
    by_cases hi : x i = x i0 <;> by_cases hj : x j = x i0 <;> simp [hS, hi, hj]
    · have : x i0 - x j ≠ 0 := sub_ne_zero.2 (Ne.symm hj)
      exact Int.one_le_abs this
    · have : x i - x i0 ≠ 0 := sub_ne_zero.2 hi
      exact Int.one_le_abs this
    · positivity
  have h2 : (S.card * Sᶜ.card + Sᶜ.card * S.card : ℤ) ≤ ∑ i, ∑ j, (x i - x j) ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => sum_le_sum fun j _ => key i j)
    simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter, sum_const,
      nsmul_eq_mul, mul_one]
  have h3 : (2 * ((m : ℤ) - 1)) ≤ ∑ i, ∑ j, (x i - x j) ^ 2 := by
    have e : (m : ℤ) = S.card + Sᶜ.card := by exact_mod_cast hs3.symm
    have a1 : (1 : ℤ) ≤ S.card := by exact_mod_cast hs1
    have a2 : (1 : ℤ) ≤ Sᶜ.card := by exact_mod_cast hs2
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]
  exact_mod_cast h3

theorem exists_third {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) : ∃ e, e ≠ a ∧ e ≠ b := by
  by_contra h
  push Not at h
  have : (univ : Finset (Fin m)) ⊆ {a, b} := by
    intro e _; by_cases he : e = a
    · simp [he]
    · simp [h e he]
  have h2 := (card_le_card this).trans card_le_two
  simp at h2; omega

theorem star : RootCongruenceForcesZero := by
  intro m q p su a b c d x n hm hq hp hpq hab h
  have hx : ∀ i, x i = x a := by
    intro i
    by_contra hi
    have h1 := le_norm_LL_sq_of_ne x i a hi
    have h2 := norm_LL_root_sq_le a b
    have h3 := norm_LL_root_sq_le c d
    have h4 : (p : ℝ) • LL m (root a b) - LL m (root c d) = (q : ℝ) • LL m (weightInvolution su x) - LL m x := by
      have := congrArg (LL m) h
      rw [map_sub, map_add, map_sub, map_zsmul, map_zsmul, LL_const_eq_zero, add_zero] at this
      simpa [Nat.cast_smul_eq_nsmul] using this
    have h5 := norm_sub_le ((p : ℝ) • LL m (root a b)) (LL m (root c d))
    have h6 := norm_sub_norm_le ((q : ℝ) • LL m (weightInvolution su x)) (LL m x)
    rw [h4] at h5
    rw [norm_smul, Real.norm_natCast] at h5 h6
    rw [norm_LL_sig] at h6
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hq' : (23 : ℝ) ≤ q := by exact_mod_cast hq
    have hp' : 2 * (p : ℝ) ≤ q := by exact_mod_cast hpq
    set A := ‖LL m (root a b)‖
    set B := ‖LL m (root c d)‖
    set X := ‖LL m x‖
    have hA : 0 ≤ A := norm_nonneg _
    have hB : 0 ≤ B := norm_nonneg _
    have hX : 0 ≤ X := norm_nonneg _
    have hA2 : A ≤ 7 / 4 * X := by
      apply le_of_sq_le_sq _ (by positivity); nlinarith
    have hB2 : B ≤ 7 / 4 * X := by
      apply le_of_sq_le_sq _ (by positivity); nlinarith
    have hX0 : 0 < X := by
      rcases hX.lt_or_eq with h | h
      · exact h
      · rw [← h] at h1; nlinarith
    have : (p : ℝ) * A ≤ q / 2 * (7 / 4 * X) := by
      apply mul_le_mul (by linarith) hA2 hA (by positivity)
    nlinarith
  refine ⟨⟨x a, funext hx⟩, ?_⟩
  have hc : ∀ i j, (p : ℤ) * root a b i - root c d i = p * root a b j - root c d j := by
    intro i j
    have e1 := congrFun h i
    have e2 := congrFun h j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at e1 e2
    rw [e1, e2]
    cases su <;> simp [weightInvolution, hx]
  obtain ⟨e, hea, heb⟩ := exists_third hm a b
  have e1 := hc a b
  have e2 := hc a e
  have e3 := hc b e
  simp only [root, Pi.sub_apply, Pi.single_apply, hab, hab.symm, hea, heb, if_true, if_false] at e1 e2 e3
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp
  split_ifs at e1 e2 e3 <;> omega

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

theorem antidiagonalOnes_mul (A : Mat m k) (a b : Fin m) : (antidiagonalOnes m k * A) a b = A a.rev b := by
  simp [antidiagonalOnes, mul_apply]

theorem mul_antidiagonalOnes (A : Mat m k) (a b : Fin m) : (A * antidiagonalOnes m k) a b = A a b.rev := by
  simp [antidiagonalOnes, mul_apply, eq_comm (a := b), Fin.rev_eq_iff]

theorem mem_torus_iff (su : Bool) (φ : k →+* k) {t : GL (Fin m) k} (ht : IsDiagonalElement t) :
    t ∈ H0 su m φ ↔ ∏ i, (t : Mat m k) i i = 1 ∧ ∀ i, if su then
      φ ((t : Mat m k) i i) * (t : Mat m k) i.rev i.rev = 1 else φ ((t : Mat m k) i i) = (t : Mat m k) i i := by
  obtain ⟨d, hd⟩ : ∃ d, (t : Mat m k) = diagonal d := ⟨_, ht.eq_diag⟩
  cases su
  · change _ ∧ _ ↔ _
    simp [hd, diagonal_map (map_zero φ), funext_iff]
  · change _ ∧ _ ↔ _
    simp only [hd, det_diagonal, diagonal_map (map_zero φ), diagonal_transpose, diagonal_apply_eq,
      if_true]
    refine and_congr_right fun _ => ⟨fun h i => ?_, fun h => ?_⟩
    · simpa [antidiagonalOnes] using congrFun (congrFun h i) i.rev
    · ext a b
      by_cases e : b = a.rev <;> simp [antidiagonalOnes, e, h]

def tau (g : kˣ) (e : Fin m → ℤ) : GL (Fin m) k :=
  ⟨diagonal fun i => (g : k) ^ e i, diagonal fun i => (g : k) ^ (-e i),
    by simp [diagonal_mul_diagonal, zpow_ne_zero], by simp [diagonal_mul_diagonal, zpow_ne_zero]⟩

theorem tau_isT (g : kˣ) (e : Fin m → ℤ) : IsDiagonalElement (tau g e) := fun _ _ h => diagonal_apply_ne _ h

theorem tau_apply (g : kˣ) (e : Fin m → ℤ) (i : Fin m) : (tau g e : Mat m k) i i = (g : k) ^ e i :=
  diagonal_apply_eq _ _

theorem prod_zpow_sum (g : kˣ) (e : Fin m → ℤ) : ∏ i, (g : k) ^ e i = (g : k) ^ ∑ i, e i := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ g.ne_zero]

theorem zpow_eq_one_iff (g : kˣ) (n : ℤ) : (g : k) ^ n = 1 ↔ (orderOf g : ℤ) ∣ n := by
  rw [orderOf_dvd_iff_zpow_eq_one, ← Units.val_eq_one, Units.val_zpow_eq_zpow_val]

variable {ℓ f : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

omit [CharP k ℓ] in
theorem Setting.f_pos (S : Setting ℓ f m k) : f ≠ 0 := by
  rintro rfl; have := S.hq; simp at this

omit [CharP k ℓ] in
theorem Setting.exists_orderOf_eq_pow_two_mul_sub_one (S : Setting ℓ f m k) : ∃ g : kˣ, orderOf g = ℓ ^ (2 * f) - 1 := by
  obtain ⟨ι⟩ := S.emb
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField ℓ (2 * f))ˣ)
  refine ⟨Units.map ι.toMonoidHom g, ?_⟩
  rw [orderOf_injective _ (Units.map_injective ι.injective), hg, Nat.card_units,
    GaloisField.card _ _ (by have := S.f_pos; omega)]

omit [CharP k ℓ] in
theorem Setting.exists_orderOf_eq_pow_sub_one (S : Setting ℓ f m k) : ∃ g : kˣ, orderOf g = ℓ ^ f - 1 := by
  obtain ⟨g, hg⟩ := S.exists_orderOf_eq_pow_two_mul_sub_one
  have hq := S.hq
  have e : ℓ ^ (2 * f) - 1 = (ℓ ^ f + 1) * (ℓ ^ f - 1) := by
    rw [mul_comm 2, pow_mul, ← Nat.sq_sub_sq]
  refine ⟨g ^ (ℓ ^ f + 1), ?_⟩
  rw [orderOf_pow_of_dvd (by omega) (by rw [hg, e]; exact dvd_mul_right _ _), hg, e,
    Nat.mul_div_cancel_left _ (by omega)]

theorem tau_triv (g : kˣ) (e n : Fin m → ℤ)
    (h : ∏ i, (tau g e : Mat m k) i i ^ n i = 1) : (orderOf g : ℤ) ∣ ∑ i, e i * n i := by
  simp only [tau_apply, ← _root_.zpow_mul, prod_zpow_sum] at h
  exact (zpow_eq_one_iff g _).1 h

theorem finiteTorusCharacters_holds : FiniteTorusCharacters := by
  intro ℓ f m _ k _ _ S su n
  have hq := S.hq
  have hm := S.hm
  constructor
  · intro h
    let o : Fin m := ⟨0, by omega⟩
    cases su
    · obtain ⟨g, hg⟩ := S.exists_orderOf_eq_pow_sub_one
      have hg' : (orderOf g : ℤ) = (ℓ ^ f : ℕ) - 1 := by rw [hg]; omega
      have : ∀ i, ∃ x : ℤ, n i - n o = (((ℓ ^ f : ℕ) : ℤ) - 1) * x := by
        intro i
        have := tau_triv g (root i o) n (h _ ((mem_torus_iff _ _ (tau_isT _ _)).2 ⟨by
          simp only [tau_apply, prod_zpow_sum]; simp [root], fun s => by
          simp only [tau_apply, iterateFrobenius_def, Bool.false_eq_true, if_false]
          rw [← zpow_natCast, ← _root_.zpow_mul, ← div_eq_one_iff_eq (zpow_ne_zero _ g.ne_zero),
            ← zpow_sub₀ g.ne_zero, zpow_eq_one_iff, hg']
          exact ⟨root i o s, by ring⟩⟩) (tau_isT _ _))
        rw [hg'] at this
        change (((ℓ ^ f : ℕ) : ℤ) - 1) ∣ n i - n o
        simpa [root, sub_mul, Pi.single_apply] using this
      choose x hx using this
      refine ⟨x, n o, funext fun i => ?_⟩
      simp only [weightInvolution, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true,
        if_false]
      linear_combination hx i
    · obtain ⟨g, hg⟩ := S.exists_orderOf_eq_pow_two_mul_sub_one
      set q : ℤ := ((ℓ ^ f : ℕ) : ℤ) with hqd
      have hq' : 23 ≤ q := by omega
      have hg' : (orderOf g : ℤ) = q ^ 2 - 1 := by
        rw [hg, Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : ℓ.Prime).pos), hqd, mul_comm 2, pow_mul]
        simp
      have : ∀ i, ∃ x : ℤ, (n i - q * n i.rev) - (n o - q * n o.rev) = (q ^ 2 - 1) * x := by
        intro i
        have := tau_triv g (root i o - q • root i.rev o.rev) n
          (h _ ((mem_torus_iff _ _ (tau_isT _ _)).2 ⟨by
          simp only [tau_apply, prod_zpow_sum]; simp [root, ← Finset.mul_sum], fun s => by
          simp only [tau_apply, iterateFrobenius_def, if_true]
          rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ g.ne_zero, zpow_eq_one_iff, hg']
          refine ⟨-root i.rev o.rev s, ?_⟩
          have e1 : root i o s.rev = root i.rev o.rev s := by
            simp [root, Pi.single_apply, Fin.rev_eq_iff]
          have e2 : root i.rev o.rev s.rev = root i o s := by
            simp [root, Pi.single_apply]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1, e2, ← hqd]
          ring⟩) (tau_isT _ _))
        rw [hg'] at this
        change q ^ 2 - 1 ∣ (n i - q * n i.rev) - (n o - q * n o.rev)
        convert this using 1
        simp [root, sub_mul, mul_sub, Pi.single_apply]
        ring
      choose x hx using this
      have h1 := hx o.rev
      rw [Fin.rev_rev] at h1
      have h2 : n o.rev - n o = (q - 1) * x o.rev := by
        apply mul_left_cancel₀ (show q + 1 ≠ 0 by omega)
        linear_combination h1
      refine ⟨x, n o.rev + x o.rev, funext fun i => ?_⟩
      simp only [weightInvolution, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, if_true]
      have h3 := hx i.rev
      rw [Fin.rev_rev] at h3
      apply mul_left_cancel₀ (show q ^ 2 - 1 ≠ 0 by nlinarith)
      linear_combination (-1 : ℤ) * hx i - q * h3 + (q + 1) * h2
  · rintro ⟨x, c, rfl⟩ t ht hT
    obtain ⟨h1, h2⟩ := (mem_torus_iff su _ hT).1 ht
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zpow_add₀ (hT.ne_zero _),
      zpow_sub₀ (hT.ne_zero _), Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_zpow,
      h1, _root_.one_zpow, mul_one, _root_.zpow_mul, zpow_natCast]
    rw [div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hT.ne_zero _))]
    cases su
    · simp only [iterateFrobenius_def, Bool.false_eq_true, if_false] at h2
      simp [weightInvolution, h2]
    · simp only [iterateFrobenius_def, if_true] at h2
      rw [← Equiv.prod_comp Fin.revPerm (fun i => (t : Mat m k) i i ^ x i)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eq_inv_of_mul_eq_one_left (h2 i)]
      simp [weightInvolution]

theorem prod_root {t : GL (Fin m) k} (ht : IsDiagonalElement t) (a b : Fin m) :
    ∏ i, (t : Mat m k) i i ^ root a b i = (t : Mat m k) a a / (t : Mat m k) b b := by
  have : ∀ a, ∏ i, (t : Mat m k) i i ^ (Pi.single a 1 : Fin m → ℤ) i = (t : Mat m k) a a := by
    intro a
    rw [Finset.prod_eq_single a] <;> simp +contextual [Pi.single_apply]
  simp only [root, Pi.sub_apply, zpow_sub₀ (ht.ne_zero _), Finset.prod_div_distrib, this]

theorem Setting.weights (S : Setting ℓ f m k) (su : Bool) {i : ℕ} (hi : i < f) {a b c d : Fin m}
    (hab : a ≠ b) (h : ∀ t ∈ Tsub (H0 su m (iterateFrobenius k ℓ f)),
      ((t : Mat m k) a a / (t : Mat m k) b b) ^ ℓ ^ i = (t : Mat m k) c c / (t : Mat m k) d d) :
    i = 0 ∧ c = a ∧ d = b := by
  have hl := (Fact.out : ℓ.Prime).two_le
  obtain ⟨x, n, e⟩ := (finiteTorusCharacters_holds ℓ f m k S su (((ℓ ^ i : ℕ) : ℤ) • root a b - root c d)).1 (by
    intro t ht hT
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zpow_sub₀ (hT.ne_zero _),
      Finset.prod_div_distrib, mul_comm ((ℓ ^ i : ℕ) : ℤ), _root_.zpow_mul, zpow_natCast,
      Finset.prod_pow, prod_root hT, h t ⟨ht, hT⟩]
    exact div_self (div_ne_zero (hT.ne_zero _) (hT.ne_zero _)))
  obtain ⟨_, h1, h2⟩ := star m (ℓ ^ f) (ℓ ^ i) su a b c d x n S.hm S.hq
    (Nat.one_le_pow _ _ (by omega))
    (le_trans (by rw [pow_succ]; nlinarith [Nat.zero_le (ℓ ^ i)])
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hi))) hab e
  exact ⟨by rcases Nat.pow_eq_one.1 h1 with h | h <;> omega, h2⟩

end ResidualImage
end
section
namespace ResidualImage
open Matrix Polynomial
variable {k : Type} [Field k] {m : ℕ}

def FrobeniusFixedSubfield₂ (k : Type) [Field k] (ℓ n : ℕ) [Fact ℓ.Prime] [CharP k ℓ] : Subfield k :=
  RingHom.eqLocusField (iterateFrobenius k ℓ n) (RingHom.id k)

variable {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem mem_frobeniusFixedSubfield₂ {n : ℕ} {x : k} : x ∈ FrobeniusFixedSubfield₂ k ℓ n ↔ x ^ ℓ ^ n = x := Iff.rfl

theorem Fq_finite_and_card_le_pow {n : ℕ} (hn : n ≠ 0) : Finite (FrobeniusFixedSubfield₂ k ℓ n) ∧ Nat.card (FrobeniusFixedSubfield₂ k ℓ n) ≤ ℓ ^ n := by
  classical
  have h1 : 1 < ℓ ^ n := Nat.one_lt_pow hn (Fact.out : ℓ.Prime).one_lt
  have hne := FiniteField.X_pow_card_sub_X_ne_zero k h1
  have hsub : (FrobeniusFixedSubfield₂ k ℓ n : Set k) ⊆ ((X ^ ℓ ^ n - X : k[X]).roots.toFinset : Set k) := by
    intro x hx
    have : x ^ ℓ ^ n = x := hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne]
    simp [this]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have h2 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h2
  refine le_trans h2 ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_))
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq k h1]

theorem gen_mem {n : ℕ} {g : kˣ} (hg : orderOf g = ℓ ^ n - 1) : (g : k) ∈ FrobeniusFixedSubfield₂ k ℓ n := by
  have h1 : 1 ≤ ℓ ^ n := Nat.one_le_pow _ _ (Fact.out : ℓ.Prime).pos
  have : (g : k) ^ (ℓ ^ n - 1) = 1 := by
    rw [← hg, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  rw [mem_frobeniusFixedSubfield₂, ← Nat.sub_add_cancel h1, pow_succ, this, one_mul]

theorem frob_indep {n : ℕ} (hn : 3 ≤ ℓ ^ n) {g : kˣ} (hg : orderOf g = ℓ ^ n - 1) :
    LinearIndependent k (fun (i : Fin n) (x : FrobeniusFixedSubfield₂ k ℓ n) => (x : k) ^ ℓ ^ (i : ℕ)) := by
  have hl := (Fact.out : ℓ.Prime).two_le
  let fr : Fin n → (FrobeniusFixedSubfield₂ k ℓ n →* k) := fun i =>
    ((iterateFrobenius k ℓ i).comp (FrobeniusFixedSubfield₂ k ℓ n).subtype).toMonoidHom
  refine (linearIndependent_monoidHom (FrobeniusFixedSubfield₂ k ℓ n) k).comp fr ?_
  intro i j hij
  have h1 : (g : k) ^ ℓ ^ (i : ℕ) = (g : k) ^ ℓ ^ (j : ℕ) := DFunLike.congr_fun hij ⟨g, gen_mem hg⟩
  have h2 : g ^ ℓ ^ (i : ℕ) = g ^ ℓ ^ (j : ℕ) := Units.ext (by simpa using h1)
  have hlt : ∀ i : Fin n, ℓ ^ (i : ℕ) ∈ Set.Iio (orderOf g) := by
    intro i
    have : ℓ ^ ((i : ℕ) + 1) ≤ ℓ ^ n := Nat.pow_le_pow_right (by omega) i.2
    have h3 : 2 * ℓ ^ (i : ℕ) ≤ ℓ ^ ((i : ℕ) + 1) := by rw [pow_succ]; nlinarith [Nat.zero_le (ℓ ^ (i : ℕ))]
    rw [Set.mem_Iio, hg]; omega
  exact Fin.ext (Nat.pow_right_injective hl (pow_injOn_Iio_orderOf (hlt i) (hlt j) h2))

theorem expand {n : ℕ} (hn : 3 ≤ ℓ ^ n) {g : kˣ} (hg : orderOf g = ℓ ^ n - 1) (Ψ : k → k)
    (hΨ : ∀ x ∈ FrobeniusFixedSubfield₂ k ℓ n, ∀ y ∈ FrobeniusFixedSubfield₂ k ℓ n, Ψ (x + y) = Ψ x + Ψ y) :
    ∃ c : Fin n → k, (∀ x ∈ FrobeniusFixedSubfield₂ k ℓ n, Ψ x = ∑ i, c i * x ^ ℓ ^ (i : ℕ)) ∧
      ∀ α ∈ FrobeniusFixedSubfield₂ k ℓ n, ∀ μ : k, (∀ x ∈ FrobeniusFixedSubfield₂ k ℓ n, Ψ (α * x) = μ * Ψ x) →
        ∀ i, c i ≠ 0 → α ^ ℓ ^ (i : ℕ) = μ := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨hfin, hcard⟩ := Fq_finite_and_card_le_pow (k := k) (ℓ := ℓ) hn0
  have hind := frob_indep hn hg
  letI : Algebra (ZMod ℓ) k := ZMod.algebra k ℓ
  letI : Algebra (ZMod ℓ) (FrobeniusFixedSubfield₂ k ℓ n) := ZMod.algebra _ ℓ
  have : Module.Finite (ZMod ℓ) (FrobeniusFixedSubfield₂ k ℓ n) := Module.Finite.of_finite
  let v : Fin n → (FrobeniusFixedSubfield₂ k ℓ n →ₗ[ZMod ℓ] k) := fun i =>
    ((iterateFrobenius k ℓ i).comp (FrobeniusFixedSubfield₂ k ℓ n).subtype).toAddMonoidHom.toZModLinearMap ℓ
  have hv : LinearIndependent k v :=
    LinearIndependent.of_comp (LinearMap.ltoFun (ZMod ℓ) _ k k) hind
  have hdim : Module.finrank k (FrobeniusFixedSubfield₂ k ℓ n →ₗ[ZMod ℓ] k) ≤ n := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod] at hcard
    exact (Nat.pow_le_pow_iff_right (Fact.out : ℓ.Prime).one_lt).1 hcard
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsp := hv.span_eq_top_of_card_eq_finrank
    (le_antisymm hv.fintype_card_le_finrank (by simpa using hdim))
  let ψ : FrobeniusFixedSubfield₂ k ℓ n →ₗ[ZMod ℓ] k :=
    (AddMonoidHom.mk' (fun x : FrobeniusFixedSubfield₂ k ℓ n => Ψ x) (fun x y => hΨ x x.2 y y.2)).toZModLinearMap ℓ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hsp ▸ Submodule.mem_top (x := ψ))
  have h1 : ∀ x ∈ FrobeniusFixedSubfield₂ k ℓ n, Ψ x = ∑ i, c i * x ^ ℓ ^ (i : ℕ) := by
    intro x hx
    have := DFunLike.congr_fun hc ⟨x, hx⟩
    rw [LinearMap.sum_apply] at this
    exact this.symm
  refine ⟨c, h1, fun α hα μ hμ i hi => ?_⟩
  have := Fintype.linearIndependent_iff.1 hind (fun i => c i * (α ^ ℓ ^ (i : ℕ) - μ)) (by
    funext x
    have e := hμ x x.2
    rw [h1 _ (mul_mem hα x.2), h1 _ x.2, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    rw [Finset.sum_apply, Pi.zero_apply, ← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]; ring) i
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hi)

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

theorem exists_unit {A : Mat m k} (hA : A - 1 ∈ M m k 1) :
    ∃ u : GL (Fin m) k, (u : Mat m k) = A ∧ det (u : Mat m k) = 1 := by
  have h0 := mem_M0_of (by omega) hA
  have hd : det A = 1 := by
    rw [det_of_upperTriangular (fun i j hij => h0 i j (by
      have : (j : ℕ) < i := hij
      omega))]
    exact Finset.prod_eq_one fun i _ => by simpa [sub_eq_zero] using hA i i (by omega)
  exact ⟨GeneralLinearGroup.mkOfDetNeZero A (by rw [hd]; exact one_ne_zero), rfl, hd⟩

def hp (h : ℤ) (A : Mat m k) : Mat m k :=
  ∑ p : Fin m × Fin m, if (p.2 : ℤ) - p.1 = h then single p.1 p.2 (A p.1 p.2) else 0

theorem hp_apply (h : ℤ) (A : Mat m k) (a b : Fin m) :
    hp h A a b = if (b : ℤ) - a = h then A a b else 0 := by
  rw [hp, Matrix.sum_apply, Finset.sum_eq_single (a, b)]
  · split_ifs <;> simp
  · rintro ⟨i, j⟩ _ hne
    split_ifs
    · exact single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact hne rfl)
    · rfl
  · simp

theorem sub_hp {h : ℤ} {A : Mat m k} (hA : A ∈ M m k h) : A - hp h A ∈ M m k (h + 1) := by
  intro a b hab
  rw [Matrix.sub_apply, hp_apply]
  split_ifs with e
  · simp
  · rw [hA a b (by omega), sub_zero]

theorem diagonal_conj_single {t : GL (Fin m) k} (ht : IsDiagonalElement t) (a b : Fin m) (x : k) :
    (t : Mat m k) * single a b x * ((t⁻¹ : GL (Fin m) k) : Mat m k) =
      single a b ((t : Mat m k) a a / (t : Mat m k) b b * x) := by
  ext i j
  rw [ht.conj_apply]
  by_cases e : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := e; simp
  · rw [single_apply_of_ne _ _ _ _ _ e, single_apply_of_ne _ _ _ _ _ e, mul_zero]

variable {ℓ f : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem mem_specialLinear_iff {g : GL (Fin m) k} : g ∈ H0 false m (iterateFrobenius k ℓ f) ↔
    det (g : Mat m k) = 1 ∧ ∀ a b, (g : Mat m k) a b ∈ FrobeniusFixedSubfield₂ k ℓ f := by
  change _ ∧ _ ↔ _
  rw [← Matrix.ext_iff]; rfl

theorem one_entry_mem (F : Subfield k) (a b : Fin m) : (1 : Mat m k) a b ∈ F := by
  rw [one_apply]; split_ifs
  · exact F.one_mem
  · exact F.zero_mem

theorem rootSL : RootData (H0 false m (iterateFrobenius k ℓ f)) (FrobeniusFixedSubfield₂ k ℓ f) (fun a b x => single a b x) where
  add a b x y := single_add _ _ _ _
  r1 a b hab x hx := by
    have hab' : (a : ℕ) < b := hab
    obtain ⟨u, hu, hd⟩ := exists_unit (A := 1 + single a b x)
      (by simpa using M_mono (single_mem_M a b x) (by omega))
    refine ⟨u, mem_specialLinear_iff.2 ⟨hd, fun i j => ?_⟩, single_mem_M a b x, by simp [hu]⟩
    rw [hu, Matrix.add_apply]
    refine add_mem (one_entry_mem _ _ _) ?_
    rw [single_apply]; split_ifs
    · exact hx
    · exact zero_mem _
  r2 h hh u hu hu' :=
    ⟨fun a b => ((u : Mat m k) - 1) a b,
      fun a b => sub_mem ((mem_specialLinear_iff.1 hu).2 a b) (one_entry_mem _ _ _), sub_hp hu'⟩
  r3 a c b hc hcb x hx := by
    refine ⟨x, hx, 1, one_mem _, ?_⟩
    have : b ≠ a := by rintro rfl; rw [Fin.lt_def] at hcb; omega
    simp [single_mul_single_of_ne _ _ _ _ this]
  r4 t ht a b x _ := diagonal_conj_single ht.2 a b x
  r6 a b _ := ⟨1, one_mem _, by simp⟩

theorem rootSubgroup_data_specialLinear (S : Setting ℓ f m k) :
    R5 (H0 false m (iterateFrobenius k ℓ f)) (FrobeniusFixedSubfield₂ k ℓ f) (fun a b x => single a b x) := by
  intro c d Φ hadd hT
  obtain ⟨g, hg⟩ := S.exists_orderOf_eq_pow_sub_one
  have hq := S.hq
  have hf := S.f_pos
  have A : ∀ a b : Fin m, (b : ℕ) = a + 1 → ∃ l : k, (∀ x ∈ FrobeniusFixedSubfield₂ k ℓ f, Φ (single a b x) = l * x) ∧
      (l ≠ 0 → c = a ∧ d = b) := by
    intro a b hab
    obtain ⟨co, h1, h2⟩ := expand (by omega) hg (fun x => Φ (single a b x)) (hadd a b hab)
    have h3 : ∀ i : Fin f, co i ≠ 0 → (i : ℕ) = 0 ∧ c = a ∧ d = b := fun i hi =>
      S.weights false i.2 (by rintro rfl; omega) fun t ht =>
        h2 _ (div_mem ((mem_specialLinear_iff.1 ht.1).2 _ _) ((mem_specialLinear_iff.1 ht.1).2 _ _)) _ (hT t ht a b hab) i hi
    refine ⟨co ⟨0, by omega⟩, fun x hx => ?_, fun h => (h3 _ h).2⟩
    rw [h1 x hx, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hi
      by_contra h
      exact hi (Fin.ext (h3 i (left_ne_zero_of_mul h)).1)
    · simp
  by_cases e : (d : ℕ) = c + 1
  · obtain ⟨l, hl, _⟩ := A c d e
    refine ⟨l, fun a b hab x hx => ?_⟩
    rw [if_pos e]
    by_cases e2 : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := e2
      simp [hl x hx]
    · obtain ⟨l', hl', h'⟩ := A a b hab
      have : l' = 0 := by
        by_contra h; exact e2 ⟨(h' h).1.symm, (h' h).2.symm⟩
      simp only [hl' x hx, this, single_apply_of_ne _ _ _ _ _ e2, zero_mul, mul_zero]
  · refine ⟨0, fun a b hab x hx => ?_⟩
    obtain ⟨l', hl', h'⟩ := A a b hab
    have : l' = 0 := by
      by_contra h; obtain ⟨rfl, rfl⟩ := h' h; exact e hab
    simp only [hl' x hx, this, if_neg e, zero_mul]

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

def adj (φ : k →+* k) (A : Mat m k) : Mat m k := of fun a b => φ (A b.rev a.rev)

section
variable (φ : k →+* k)
theorem adj_apply (A : Mat m k) (a b : Fin m) : adj φ A a b = φ (A b.rev a.rev) := rfl

theorem antidiagonalOnes_mul_self : antidiagonalOnes m k * antidiagonalOnes m k = 1 := by
  ext a b; rw [antidiagonalOnes_mul]; simp [antidiagonalOnes, one_apply, eq_comm]

theorem adj_eq (A : Mat m k) : adj φ A = antidiagonalOnes m k * (A.map φ)ᵀ * antidiagonalOnes m k := by
  ext a b; rw [mul_antidiagonalOnes, antidiagonalOnes_mul]; rfl

theorem adj_mul (A B : Mat m k) : adj φ (A * B) = adj φ B * adj φ A := by
  simp only [adj_eq, Matrix.map_mul, transpose_mul, mul_assoc]
  rw [← mul_assoc (antidiagonalOnes m k) (antidiagonalOnes m k), antidiagonalOnes_mul_self, one_mul]

theorem adj_add (A B : Mat m k) : adj φ (A + B) = adj φ A + adj φ B := by ext; simp [adj_apply]
theorem adj_sub (A B : Mat m k) : adj φ (A - B) = adj φ A - adj φ B := by ext; simp [adj_apply]
theorem adj_zero : adj φ (0 : Mat m k) = 0 := by ext; simp [adj_apply]
theorem adj_smul (s : k) (A : Mat m k) : adj φ (s • A) = φ s • adj φ A := by ext; simp [adj_apply]
theorem adj_one : adj φ (1 : Mat m k) = 1 := by
  ext a b; simp [adj_apply, one_apply, eq_comm]

theorem adj_single (a b : Fin m) (x : k) : adj φ (single a b x) = single b.rev a.rev (φ x) := by
  ext i j
  simp only [adj_apply, single_apply, Fin.rev_eq_iff, apply_ite φ, map_zero, and_comm]

theorem adj_mem {h : ℤ} {A : Mat m k} (hA : A ∈ M m k h) : adj φ A ∈ M m k h := by
  intro a b hab
  rw [adj_apply, hA _ _ (by simp only [Fin.val_rev]; omega), map_zero]

theorem mem_specialUnitary_iff₂ {g : GL (Fin m) k} : g ∈ H0 true m φ ↔
    det (g : Mat m k) = 1 ∧ adj φ (g : Mat m k) * g = 1 := by
  change _ ∧ _ ↔ _
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [adj_eq, mul_assoc, mul_assoc, ← mul_assoc _ _ (g : Mat m k), h, antidiagonalOnes_mul_self]
  · have := congrArg (antidiagonalOnes m k * ·) h
    simpa only [adj_eq, ← mul_assoc, antidiagonalOnes_mul_self, one_mul, mul_one] using this

def sk (A : Mat m k) : Mat m k := A - adj φ A

def SkewElementaryMatrix (a b : Fin m) (x : k) : Mat m k := sk φ (single a b x)

theorem XU_eq_single_sub_single (a b : Fin m) (x : k) : SkewElementaryMatrix φ a b x = single a b x - single b.rev a.rev (φ x) := by
  rw [SkewElementaryMatrix, sk, adj_single]

theorem sk_mem {h : ℤ} {A : Mat m k} (hA : A ∈ M m k h) : sk φ A ∈ M m k h :=
  sub_mem hA (adj_mem φ hA)

theorem sk_comm {A Y : Mat m k} (hY : adj φ Y = -Y) : sk φ A * Y - Y * sk φ A = sk φ (A * Y - Y * A) := by
  simp only [sk, adj_sub, adj_mul, hY]; noncomm_ring

theorem sk_comm' {A Y : Mat m k} (hY : adj φ Y = -Y) : Y * sk φ A - sk φ A * Y = sk φ (Y * A - A * Y) := by
  simp only [sk, adj_sub, adj_mul, hY]; noncomm_ring

theorem adjoint_skewElementaryMatrix (a b : Fin m) {x : k} (hx : φ (φ x) = x) : adj φ (SkewElementaryMatrix φ a b x) = -SkewElementaryMatrix φ a b x := by
  simp only [XU_eq_single_sub_single, adj_sub, adj_single, Fin.rev_rev, hx, neg_sub]

theorem XU_cube_eq_zero {a b : Fin m} (hab : a < b) (x : k) : SkewElementaryMatrix φ a b x * SkewElementaryMatrix φ a b x * SkewElementaryMatrix φ a b x = 0 := by
  have h1 : b ≠ a := hab.ne'
  have h2 : a.rev ≠ b.rev := fun h => h1 (Fin.rev_injective h).symm
  have h3 : b ≠ b.rev ∨ a.rev ≠ a := by
    by_contra h
    push Not at h
    have e1 := congrArg Fin.val h.1
    have e2 := congrArg Fin.val h.2
    rw [Fin.lt_def] at hab
    simp only [Fin.val_rev] at e1 e2; omega
  rw [XU_eq_single_sub_single]
  have e1 : single a b x * single a b x = (0 : Mat m k) := single_mul_single_of_ne _ _ _ _ h1 _
  have e2 : single b.rev a.rev (φ x) * single b.rev a.rev (φ x) = (0 : Mat m k) :=
    single_mul_single_of_ne _ _ _ _ h2 _
  have e3 : single a b x * single b.rev a.rev (φ x) = (0 : Mat m k) ∨
      single b.rev a.rev (φ x) * single a b x = (0 : Mat m k) :=
    h3.imp (fun h => single_mul_single_of_ne _ _ _ _ h _) (fun h => single_mul_single_of_ne _ _ _ _ h _)
  generalize single a b x = E at *
  generalize single b.rev a.rev (φ x) = E' at *
  have e : (E - E') * (E - E') * (E - E') = E * E * E - E * E * E' - E * E' * E + E * (E' * E')
    - E' * (E * E) + E' * E * E' + E' * E' * E - E' * E' * E' := by noncomm_ring
  rw [e, e1, e2]
  rcases e3 with h | h
  · rw [mul_assoc E' E E', h]; simp
  · rw [mul_assoc E E' E, h]; simp
end

variable {ℓ f : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem mem_F2 {x : k} : x ∈ FrobeniusFixedSubfield₂ k ℓ (2 * f) ↔
    iterateFrobenius k ℓ f (iterateFrobenius k ℓ f x) = x := by
  rw [mem_frobeniusFixedSubfield₂, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, two_mul]

theorem frob_mem {n : ℕ} {x : k} (hx : x ∈ FrobeniusFixedSubfield₂ k ℓ n) : iterateFrobenius k ℓ f x ∈ FrobeniusFixedSubfield₂ k ℓ n :=
  pow_mem hx _

theorem specialUnitary_entry_mem_frobeniusFixedSubfield {g : GL (Fin m) k} (hg : g ∈ H0 true m (iterateFrobenius k ℓ f)) (a b : Fin m) :
    (g : Mat m k) a b ∈ FrobeniusFixedSubfield₂ k ℓ (2 * f) := by
  have h := ((mem_specialUnitary_iff₂ _).1 hg).2
  have h1 := congrArg (adj (iterateFrobenius k ℓ f)) (mul_eq_one_comm.1 h)
  rw [adj_mul, adj_one] at h1
  have h2 : adj (iterateFrobenius k ℓ f) (adj (iterateFrobenius k ℓ f) (g : Mat m k)) = g := by
    rw [← mul_one (adj _ (adj _ _)), ← h, ← mul_assoc, h1, one_mul]
  have := congrFun (congrFun h2 a) b
  rw [adj_apply, adj_apply, Fin.rev_rev, Fin.rev_rev] at this
  exact mem_F2.2 this

theorem Setting.exists_z (S : Setting ℓ f m k) :
    ∃ z ∈ FrobeniusFixedSubfield₂ k ℓ (2 * f), z - iterateFrobenius k ℓ f z ≠ 0 := by
  obtain ⟨g, hg⟩ := S.exists_orderOf_eq_pow_two_mul_sub_one
  have hq := S.hq
  refine ⟨g, gen_mem hg, fun h => ?_⟩
  rw [sub_eq_zero, iterateFrobenius_def] at h
  have h1 : g ^ (ℓ ^ f - 1) = 1 := by
    apply mul_right_cancel (b := g)
    rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul]
    exact Units.ext (by simpa using h.symm)
  have h2 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
  rw [hg, two_mul, pow_add] at h2
  have : 23 * ℓ ^ f ≤ ℓ ^ f * ℓ ^ f := Nat.mul_le_mul_right _ hq
  omega

theorem Setting.exists_eps (S : Setting ℓ f m k) :
    ∃ ε ∈ FrobeniusFixedSubfield₂ k ℓ (2 * f), ε + iterateFrobenius k ℓ f ε = 1 := by
  have : ∃ w ∈ FrobeniusFixedSubfield₂ k ℓ (2 * f), w + iterateFrobenius k ℓ f w ≠ 0 := by
    obtain ⟨z, hz, hz'⟩ := S.exists_z
    by_contra h
    push Not at h
    have h1 := h 1 (one_mem _)
    rw [map_one] at h1
    exact hz' (by linear_combination z * h1 - h z hz)
  obtain ⟨w, hw, hw'⟩ := this
  refine ⟨w / (w + iterateFrobenius k ℓ f w), div_mem hw (add_mem hw (frob_mem hw)), ?_⟩
  rw [map_div₀, map_add, mem_F2.1 hw, add_comm _ w, ← add_div, div_self hw']

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ} {ℓ f : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem iterateFrobenius_torus_div {t : GL (Fin m) k} (ht : t ∈ Tsub (H0 true m (iterateFrobenius k ℓ f))) (a b : Fin m) :
    iterateFrobenius k ℓ f ((t : Mat m k) a a / (t : Mat m k) b b) =
      (t : Mat m k) b.rev b.rev / (t : Mat m k) a.rev a.rev := by
  have h := ((mem_torus_iff true _ ht.2).1 ht.1).2
  simp only [if_true] at h
  rw [map_div₀, eq_inv_of_mul_eq_one_left (h a), eq_inv_of_mul_eq_one_left (h b), inv_div_inv]

theorem single_sub (a b : Fin m) (x y : k) :
    (single a b (x - y) : Mat m k) = single a b x - single a b y := by
  rw [sub_eq_add_neg, single_add, ← single_neg, sub_eq_add_neg]

theorem rootSU (S : Setting ℓ f m k) : RootData (H0 true m (iterateFrobenius k ℓ f)) (FrobeniusFixedSubfield₂ k ℓ (2 * f))
    (SkewElementaryMatrix (iterateFrobenius k ℓ f)) where
  add a b x y := by simp only [XU_eq_single_sub_single, map_add, single_add]; abel
  r1 a b hab x hx := by
    have hab' : (a : ℕ) < b := hab
    obtain ⟨ε, hε, hε'⟩ := S.exists_eps
    have hY : SkewElementaryMatrix (iterateFrobenius k ℓ f) a b x ∈ M m k (b - a) := sk_mem _ (single_mem_M a b x)
    have h1 := adjoint_skewElementaryMatrix (iterateFrobenius k ℓ f) a b (mem_F2.1 hx)
    have h3 := XU_cube_eq_zero (iterateFrobenius k ℓ f) hab x
    generalize SkewElementaryMatrix (iterateFrobenius k ℓ f) a b x = Y at *
    have hY2 : ε • (Y * Y) ∈ M m k (b - a + 1) := Submodule.smul_mem _ _ (M_mul hY hY (by omega))
    obtain ⟨u, hu, hd⟩ := exists_unit (A := 1 + Y + ε • (Y * Y)) (by
      rw [add_assoc, add_sub_cancel_left]
      exact add_mem (M_mono hY (by omega)) (M_mono hY2 (by omega)))
    refine ⟨u, (mem_specialUnitary_iff₂ _).2 ⟨hd, ?_⟩, hY, by rw [hu]; convert hY2 using 1; abel⟩
    have h4 : Y * (Y * Y) = 0 := by rw [← mul_assoc, h3]
    rw [hu, adj_add, adj_add, adj_smul, adj_mul, adj_one, h1, eq_sub_of_add_eq' hε']
    simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, mul_assoc, h4, mul_zero, smul_zero, neg_zero, add_zero, sub_smul, one_smul, sub_mul]
    abel
  r2 h hh u hu hu' := by
    obtain ⟨ε, hε, hε'⟩ := S.exists_eps
    refine ⟨fun a b => (ε • ((u : Mat m k) - 1)) a b,
      fun a b => mul_mem hε (sub_mem (specialUnitary_entry_mem_frobeniusFixedSubfield hu a b) (one_entry_mem _ _ _)), ?_⟩
    have h1 := ((mem_specialUnitary_iff₂ _).1 hu).2
    obtain ⟨A, hA⟩ : ∃ A, (u : Mat m k) = 1 + A := ⟨u - 1, by abel⟩
    rw [hA] at h1 hu' ⊢
    rw [add_sub_cancel_left] at hu' ⊢
    let π : Mat m k →+ Mat m k := AddMonoidHom.mk' (sk (iterateFrobenius k ℓ f))
      (fun X Y => by simp only [sk, adj_add]; abel)
    have e : ∑ p : Fin m × Fin m, (if (p.2 : ℤ) - p.1 = h then
        SkewElementaryMatrix (iterateFrobenius k ℓ f) p.1 p.2 ((ε • A) p.1 p.2) else 0) = π (hp h (ε • A)) := by
      rw [hp, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rfl
      · rw [map_zero]
    have h2 : π (ε • A - hp h (ε • A)) ∈ M m k (h + 1) :=
      sk_mem _ (sub_hp (Submodule.smul_mem _ _ hu'))
    have h3 : A + adj (iterateFrobenius k ℓ f) A ∈ M m k (h + 1) := by
      have := neg_mem (M_mul (adj_mem (iterateFrobenius k ℓ f) hu') hu' (by omega : h + 1 ≤ _))
      convert this using 1
      rw [adj_add, adj_one] at h1
      rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 h1]; noncomm_ring
    have h4 : π (ε • A) = ε • A - (1 - ε) • adj (iterateFrobenius k ℓ f) A := by
      change sk _ _ = _
      rw [sk, adj_smul, eq_sub_of_add_eq' hε']
    rw [e]
    convert add_mem h2 (Submodule.smul_mem _ (1 - ε) h3) using 1
    rw [map_sub, h4]; module
  r3 a c b hc hcb x hx := by
    have hcb' : (c : ℕ) < b := hcb
    have hba : b ≠ a := by rintro rfl; omega
    obtain ⟨z, hz, hz'⟩ := S.exists_z
    have hw := sub_mem hz (frob_mem (f := f) hz)
    by_cases h1 : c = a.rev
    · refine ⟨z, hz, x / (z - iterateFrobenius k ℓ f z), div_mem hx hw, ?_⟩
      rw [SkewElementaryMatrix.eq_1 _ c b, sk_comm' _ (adjoint_skewElementaryMatrix _ a c (mem_F2.1 hz)), SkewElementaryMatrix.eq_1 _ a b, XU_eq_single_sub_single,
        ← h1, show c.rev = a by rw [h1, Fin.rev_rev], ← single_sub, single_mul_single_same,
        single_mul_single_of_ne _ _ _ _ hba, sub_zero, mul_div_cancel₀ _ hz']
    · have h1' : c.rev ≠ a := fun h => h1 (by rw [← h, Fin.rev_rev])
      by_cases h2 : c = b.rev
      · refine ⟨x / (z - iterateFrobenius k ℓ f z), div_mem hx hw, z, hz, ?_⟩
        rw [SkewElementaryMatrix.eq_1 _ a c, sk_comm _ (adjoint_skewElementaryMatrix _ c b (mem_F2.1 hz)), SkewElementaryMatrix.eq_1 _ a b, XU_eq_single_sub_single,
          ← h2, show c.rev = b by rw [h2, Fin.rev_rev], ← single_sub, single_mul_single_same,
          single_mul_single_of_ne _ _ _ _ hba, sub_zero, div_mul_cancel₀ _ hz']
      · refine ⟨x, hx, 1, one_mem _, ?_⟩
        rw [SkewElementaryMatrix.eq_1 _ a c, sk_comm _ (adjoint_skewElementaryMatrix _ c b (mem_F2.1 (one_mem _))), SkewElementaryMatrix.eq_1 _ a b, XU_eq_single_sub_single,
          mul_sub, sub_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hba,
          single_mul_single_of_ne _ _ _ _ h1', single_mul_single_of_ne _ _ _ _ h2]
        simp
  r4 t ht a b x _ := by
    rw [XU_eq_single_sub_single, XU_eq_single_sub_single, mul_sub, sub_mul, diagonal_conj_single ht.2, diagonal_conj_single ht.2, map_mul, iterateFrobenius_torus_div ht]
  r6 a b _ := by
    obtain ⟨z, hz, hz'⟩ := S.exists_z
    refine ⟨z, hz, ?_⟩
    rw [XU_eq_single_sub_single, Matrix.sub_apply, single_apply_same, single_apply]
    split_ifs
    · exact hz'
    · rintro h
      rw [sub_zero] at h
      simp [h] at hz'

theorem rootSubgroup_data_specialUnitary (S : Setting ℓ f m k) : R5 (H0 true m (iterateFrobenius k ℓ f)) (FrobeniusFixedSubfield₂ k ℓ (2 * f))
    (SkewElementaryMatrix (iterateFrobenius k ℓ f)) := by
  intro c d Φ hadd hT
  obtain ⟨g, hg⟩ := S.exists_orderOf_eq_pow_two_mul_sub_one
  have hq := S.hq
  have hf := S.f_pos
  have hq2 : 3 ≤ ℓ ^ (2 * f) := by rw [two_mul, pow_add]; nlinarith
  have A : ∀ a b : Fin m, (b : ℕ) = a + 1 → ∃ l₁ l₂ : k, (∀ x ∈ FrobeniusFixedSubfield₂ k ℓ (2 * f),
      Φ (SkewElementaryMatrix (iterateFrobenius k ℓ f) a b x) = l₁ * x + l₂ * iterateFrobenius k ℓ f x) ∧
      (l₁ ≠ 0 → c = a ∧ d = b) ∧ (l₂ ≠ 0 → c = b.rev ∧ d = a.rev) := by
    intro a b hab
    have hne : a ≠ b := by rintro rfl; omega
    obtain ⟨co, h1, h2⟩ := expand hq2 hg (fun x => Φ (SkewElementaryMatrix (iterateFrobenius k ℓ f) a b x)) (hadd a b hab)
    have h2' := fun (i : Fin (2 * f)) (hi : co i ≠ 0) t
      (ht : t ∈ Tsub (H0 true m (iterateFrobenius k ℓ f))) =>
      h2 _ (div_mem (specialUnitary_entry_mem_frobeniusFixedSubfield ht.1 _ _) (specialUnitary_entry_mem_frobeniusFixedSubfield ht.1 _ _)) _ (hT t ht a b hab) i hi
    have h3 : ∀ i : Fin (2 * f), co i ≠ 0 → (i : ℕ) < f → (i : ℕ) = 0 ∧ c = a ∧ d = b :=
      fun i hi hi' => S.weights true hi' hne (h2' i hi)
    have h4 : ∀ i : Fin (2 * f), co i ≠ 0 → f ≤ i → (i : ℕ) - f = 0 ∧ c = b.rev ∧ d = a.rev :=
      fun i hi hi' => S.weights true (by have := i.2; omega)
        (fun h => hne (Fin.rev_injective h).symm) fun t ht => by
          rw [← iterateFrobenius_torus_div ht, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
          exact h2' i hi t ht
    refine ⟨co ⟨0, by omega⟩, co ⟨f, by omega⟩, fun x hx => ?_, fun h => (h3 _ h (by simp; omega)).2,
      fun h => (h4 _ h le_rfl).2⟩
    rw [h1 x hx, Finset.sum_eq_add ⟨0, by omega⟩ ⟨f, by omega⟩]
    · simp [iterateFrobenius_def]
    · intro h; exact hf (congrArg Fin.val h).symm
    · intro i _ hi
      by_contra h
      rcases lt_or_ge (i : ℕ) f with e | e
      · exact hi.1 (Fin.ext (h3 i (left_ne_zero_of_mul h) e).1)
      · exact hi.2 (Fin.ext (by have := (h4 i (left_ne_zero_of_mul h) e).1; simp only; omega))
    · simp
    · simp
  by_cases e : (d : ℕ) = c + 1
  · obtain ⟨l₁, l₂, hl, -, hl2⟩ := A c d e
    have B : ∀ x ∈ FrobeniusFixedSubfield₂ k ℓ (2 * f), Φ (SkewElementaryMatrix (iterateFrobenius k ℓ f) c d x) =
        l₁ * SkewElementaryMatrix (iterateFrobenius k ℓ f) c d x c d := by
      intro x hx
      rw [hl x hx, XU_eq_single_sub_single, Matrix.sub_apply, single_apply_same, single_apply]
      split_ifs with e2
      · have e3 : SkewElementaryMatrix (iterateFrobenius k ℓ f) c d 1 = SkewElementaryMatrix (iterateFrobenius k ℓ f) c d 0 := by
          rw [XU_eq_single_sub_single, XU_eq_single_sub_single, e2.1, e2.2]; simp
        have e4 := hl 1 (one_mem _)
        rw [e3, hl 0 (zero_mem _)] at e4
        simp only [map_zero, map_one, mul_zero, mul_one, add_zero] at e4
        linear_combination (-iterateFrobenius k ℓ f x) * e4
      · have : l₂ = 0 := by
          by_contra h; exact e2 ⟨(hl2 h).1.symm, (hl2 h).2.symm⟩
        simp [this]
    refine ⟨l₁, fun a b hab x hx => ?_⟩
    rw [if_pos e]
    by_cases e2 : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := e2
      exact B x hx
    by_cases e3 : b.rev = c ∧ a.rev = d
    · obtain ⟨rfl, rfl⟩ := e3
      have : SkewElementaryMatrix (iterateFrobenius k ℓ f) a b x =
          SkewElementaryMatrix (iterateFrobenius k ℓ f) b.rev a.rev (-iterateFrobenius k ℓ f x) := by
        rw [XU_eq_single_sub_single, XU_eq_single_sub_single, map_neg, mem_F2.1 hx, Fin.rev_rev, Fin.rev_rev, ← single_neg, ← single_neg]
        abel
      rw [this]; exact B _ (neg_mem (frob_mem hx))
    · obtain ⟨l, l', hl', h', h''⟩ := A a b hab
      have h1 : l = 0 := by
        by_contra h; exact e2 ⟨(h' h).1.symm, (h' h).2.symm⟩
      have h2 : l' = 0 := by
        by_contra h; exact e3 ⟨(h'' h).1.symm, (h'' h).2.symm⟩
      rw [hl' x hx, h1, h2, XU_eq_single_sub_single, Matrix.sub_apply, single_apply_of_ne _ _ _ _ _ e2,
        single_apply_of_ne _ _ _ _ _ e3]
      simp
  · refine ⟨0, fun a b hab x hx => ?_⟩
    obtain ⟨l, l', hl', h', h''⟩ := A a b hab
    have h1 : l = 0 := by
      by_contra h; obtain ⟨rfl, rfl⟩ := h' h; exact e hab
    have h2 : l' = 0 := by
      by_contra h; obtain ⟨rfl, rfl⟩ := h'' h
      apply e; simp only [Fin.val_rev]; have := b.2; omega
    simp only [hl' x hx, h1, h2, if_neg e, zero_mul, add_zero]

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ} {ℓ f : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem Setting.exists_a (S : Setting ℓ f m k) :
    ∃ a ∈ FrobeniusFixedSubfield₂ k ℓ (2 * f), iterateFrobenius k ℓ f a * a = -1 := by
  rcases (Fact.out : ℓ.Prime).eq_two_or_odd' with h | h
  · subst h
    exact ⟨1, one_mem _, by rw [map_one, one_mul, CharTwo.neg_eq]⟩
  · obtain ⟨g, hg⟩ := S.exists_orderOf_eq_pow_two_mul_sub_one
    obtain ⟨r, hr⟩ := (h.pow : Odd (ℓ ^ f))
    have hq := S.hq
    rw [two_mul, pow_add, hr] at hg
    have hg' : orderOf g = r * (2 * r + 2) * 2 := by
      rw [hg]; apply Nat.sub_eq_of_eq_add; ring
    refine ⟨(g : k) ^ r, pow_mem (gen_mem (by rw [two_mul, pow_add, hr, hg])) _, ?_⟩
    rw [iterateFrobenius_def, ← pow_succ, ← pow_mul, hr]
    have h1 : ((g : k) ^ (r * (2 * r + 2))) ^ 2 = 1 := by
      rw [← pow_mul, ← hg', ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    refine (sq_eq_one_iff.1 h1).resolve_left fun h2 => ?_
    have h3 : g ^ (r * (2 * r + 2)) = 1 := Units.ext (by simpa using h2)
    have h4 : 0 < r * (2 * r + 2) := Nat.mul_pos (by omega) (by omega)
    have := Nat.le_of_dvd h4 (orderOf_dvd_of_pow_eq_one h3)
    omega

theorem Setting.exists_P (S : Setting ℓ f m k) : ∃ P : Mat m k,
    (P.map (iterateFrobenius k ℓ f))ᵀ * P = antidiagonalOnes m k := by
  obtain ⟨a, ha, ha'⟩ := S.exists_a
  obtain ⟨z, hz, hz'⟩ := S.exists_z
  rw [mem_F2] at ha hz
  generalize iterateFrobenius k ℓ f = φ at *
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz'
  have hz1 : φ z ≠ 0 := (map_ne_zero φ).2 hz0
  have hz2 : φ z - z ≠ 0 := fun h => hz' (by linear_combination -h)
  let p : Fin m → k := fun j => if j.rev < j then φ z / (z - φ z) * a else 1
  let r : Fin m → k := fun j => if j.rev < j then z / (z - φ z) else if j = j.rev then 0 else a
  refine ⟨diagonal p + antidiagonalOnes m k * diagonal r, ?_⟩
  have hJ : ((antidiagonalOnes m k).map φ)ᵀ = antidiagonalOnes m k := by
    ext i j; simp [antidiagonalOnes, apply_ite φ, eq_comm (a := i), Fin.rev_eq_iff]
  rw [Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_add, transpose_mul, hJ,
    diagonal_map (map_zero φ), diagonal_map (map_zero φ), diagonal_transpose, diagonal_transpose,
    add_mul, mul_add, mul_add, mul_assoc _ (antidiagonalOnes m k) (antidiagonalOnes m k * _), ← mul_assoc (antidiagonalOnes m k),
    antidiagonalOnes_mul_self, one_mul, ← mul_assoc]
  ext i j
  simp only [Matrix.add_apply, diagonal_mul_diagonal, mul_diagonal, diagonal_mul, diagonal_apply,
    antidiagonalOnes, of_apply]
  rcases lt_trichotomy i i.rev with h | h | h
  · by_cases e : i = j
    · subst e
      simp [p, r, h.ne, h.not_gt, ha']
    · by_cases e2 : j = i.rev
      · subst e2
        simp only [p, r, h.ne, h.not_gt, h, Fin.rev_rev, if_true, if_false, map_one]
        field_simp
        linear_combination φ z * ha'
      · simp [e, e2]
  · by_cases e : i = j
    · subst e
      simp [p, r, ← h]
    · simp [e, ← h, Ne.symm e]
  · by_cases e : i = j
    · subst e
      simp only [p, r, h.ne', h, if_true, if_false, map_mul, map_div₀, map_sub, hz]
      field_simp
      linear_combination φ z * z * ha'
    · by_cases e2 : j = i.rev
      · subst e2
        simp only [p, r, h.ne', h.ne, h.not_gt, h, Fin.rev_rev, if_true, if_false, map_mul, map_div₀,
          map_sub, hz]
        field_simp
        linear_combination z * ha'
      · simp [e, e2]

theorem mem_twistedSpecialUnitaryGroup_of_conj_mem (φ : k →+* k) (P : GL (Fin m) k) (J J' : Mat m k)
    (h : ((P : Mat m k).map φ)ᵀ * J' * P = J) {g : GL (Fin m) k} (hg : P * g * P⁻¹ ∈ TwistedSpecialUnitaryGroup φ J') :
    g ∈ TwistedSpecialUnitaryGroup φ J := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨by rwa [Units.val_mul, Units.val_mul, det_units_conj] at h1, ?_⟩
  have e : (P : Mat m k) * g = ((P * g * P⁻¹ : GL (Fin m) k) : Mat m k) * P := by simp
  calc _ = (((P : Mat m k) * g).map φ)ᵀ * J' * ((P : Mat m k) * g) := by
        rw [← h, Matrix.map_mul, transpose_mul]; simp only [mul_assoc]
    _ = ((P : Mat m k).map φ)ᵀ * ((((P * g * P⁻¹ : GL (Fin m) k) : Mat m k).map φ)ᵀ * J' *
          ((P * g * P⁻¹ : GL (Fin m) k) : Mat m k)) * P := by
        rw [e, Matrix.map_mul, transpose_mul]; simp only [mul_assoc]
    _ = J := by rw [h2, h]

theorem Setting.twistedSpecialUnitaryGroup_one_eq_map_conj (S : Setting ℓ f m k) : ∃ P : GL (Fin m) k, TwistedSpecialUnitaryGroup (iterateFrobenius k ℓ f) 1 =
    (TwistedSpecialUnitaryGroup (iterateFrobenius k ℓ f) (antidiagonalOnes m k)).map (MulAut.conj P).toMonoidHom := by
  obtain ⟨P, hP⟩ := S.exists_P
  have h1 : antidiagonalOnes m k * (P.map (iterateFrobenius k ℓ f))ᵀ * P = 1 := by rw [mul_assoc, hP, antidiagonalOnes_mul_self]
  let Q : GL (Fin m) k := ⟨P, _, mul_eq_one_comm.1 h1, h1⟩
  have hQ : ((Q : Mat m k).map (iterateFrobenius k ℓ f))ᵀ * 1 * Q = antidiagonalOnes m k := by
    rw [mul_one]; exact hP
  have hQ' : (((Q⁻¹ : GL (Fin m) k) : Mat m k).map (iterateFrobenius k ℓ f))ᵀ * antidiagonalOnes m k *
      ((Q⁻¹ : GL (Fin m) k) : Mat m k) = 1 := by
    rw [← hQ, mul_one, ← mul_assoc, ← transpose_mul, ← Matrix.map_mul, mul_assoc, Units.mul_inv]
    simp
  refine ⟨Q, le_antisymm ?_ ?_⟩
  · intro g hg
    exact ⟨Q⁻¹ * g * Q, mem_twistedSpecialUnitaryGroup_of_conj_mem _ Q _ 1 hQ (by simpa [mul_assoc] using hg), by simp [mul_assoc]⟩
  · rintro _ ⟨g, hg, rfl⟩
    apply mem_twistedSpecialUnitaryGroup_of_conj_mem _ Q⁻¹ _ _ hQ'
    simpa [mul_assoc] using hg

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

theorem adModScalars_mk (H : Subgroup (GL (Fin m) k)) (g : H) (X : Mat m k) :
    adModScalars H g (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk ((g.1 : Mat m k) * X * ((g.1⁻¹ : GL (Fin m) k) : Mat m k)) := by
  simp [adModScalars, ad, mul_assoc]

theorem torus_conj_mem_unitriangularSubgroup {G : Subgroup (GL (Fin m) k)} {t u : GL (Fin m) k} (ht : t ∈ Tsub G)
    (hu : u ∈ UnitriangularSubgroup₃ G) : t * u * t⁻¹ ∈ UnitriangularSubgroup₃ G :=
  (Lead.lead_torus_conj (h := 1) ht ⟨hu.1, isUpperUnitriangular_iff_sub_one_mem.1 hu.2, by simp⟩).memU le_rfl

theorem equivariant_cocycle_eq_coboundary_diagonal {G S : Subgroup (GL (Fin m) k)} (hK : KeyHom G) (hm : 2 ≤ m) (hS : UnitriangularSubgroup₃ G ≤ S)
    (c : S → Mat m k ⧸ scalars m k) (hc : ∀ u v, c (u * v) = adModScalars S u (c v) + c u)
    (hT : ∀ t : G, IsDiagonalElement t.1 → ∀ u v : S, v.1 = t.1 * u.1 * t.1⁻¹ → c v = adModScalars G t (c u)) :
    ∃ d : Fin m → k, d ⟨0, by omega⟩ = 0 ∧ ∀ u : S, u.1 ∈ UnitriangularSubgroup₃ G →
      c u = adModScalars S u (Submodule.Quotient.mk (diagonal d)) - Submodule.Quotient.mk (diagonal d) := by
  classical
  choose l hl using (scalars m k).mkQ_surjective
  simp only [Submodule.mkQ_apply] at hl
  let C : GL (Fin m) k → Mat m k := fun g => if h : g ∈ S then l (c ⟨g, h⟩) else 0
  have hC : ∀ u (h : u ∈ S), Submodule.Quotient.mk (C u) = c ⟨u, h⟩ := fun u h => by
    simp only [C, dif_pos h, hl]
  obtain ⟨d, hd, hd'⟩ := Coc.exists_diag hK (C := C) ⟨by
    intro u hu v hv
    rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_add, ← adModScalars_mk S ⟨u, hS hu⟩, hC _ (hS hu),
      hC _ (hS hv), hC _ (hS (mul_mem hu hv)), ← hc]
    rfl, by
    intro t ht u hu
    rw [← Submodule.Quotient.eq, ← adModScalars_mk G ⟨t, ht.1⟩, hC _ (hS hu), hC _ (hS (torus_conj_mem_unitriangularSubgroup ht hu))]
    exact hT ⟨t, ht.1⟩ ht.2 _ _ rfl⟩ hm
  refine ⟨d, hd, fun u hu => ?_⟩
  rw [adModScalars_mk, ← Submodule.Quotient.mk_sub, ← hC u.1 u.2, Submodule.Quotient.eq]
  exact hd' u hu

theorem cocycle_conj₄ {H V : Type} [Group H] [AddCommGroup V] [Module k V] (ρ : Representation k H V)
    {c : H → V} (hc : ∀ g h, c (g * h) = ρ g (c h) + c g) {t : H} (h1 : c t = 0) (h2 : c t⁻¹ = 0)
    (u : H) : c (t * u * t⁻¹) = ρ t (c u) := by
  rw [hc, hc, h1, h2]; simp

theorem H1_pair (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ] (hm : 2 ≤ m) {G H : Subgroup (GL (Fin m) k)}
    [Finite H] (hGH : G ≤ H) (hind : ¬ ℓ ∣ G.relIndex H) (hG : Simple G) (hK : KeyHom G) :
    Subsingleton (groupCohomology.H1 (Rep.of (Representation.trivial k H k))) ∧
    Subsingleton (groupCohomology.H1 (Rep.of (adModScalars H))) := by
  classical
  constructor
  · apply subsingleton_H1_of_torus_unitriangular ℓ (by omega) hGH hind hG
    intro c hc h0
    let ψ : GL (Fin m) k → k := fun g => if h : g ∈ H then c ⟨g, h⟩ else 0
    have hψ : ∀ u (h : u ∈ H), ψ u = c ⟨u, h⟩ := fun u h => by simp only [ψ, dif_pos h]
    obtain ⟨lam, hl⟩ := hK ⟨0, by omega⟩ ⟨0, by omega⟩ ψ (by
      intro u hu v hv
      rw [hψ _ (hGH hu.1), hψ _ (hGH hv.1), hψ _ (hGH (mul_mem hu hv).1), add_comm]
      exact hc ⟨u, _⟩ ⟨v, _⟩) (by
      intro t ht u hu
      rw [hψ _ (hGH hu.1), hψ _ (hGH (torus_conj_mem_unitriangularSubgroup ht hu).1), div_self (ht.2.ne_zero _), one_mul]
      exact cocycle_conj₄ _ hc (h0 ⟨t, hGH ht.1⟩ ht) (h0 _ (inv_mem ht)) ⟨u, _⟩)
    refine ⟨0, fun u hu => ?_⟩
    rw [← hψ u.1 u.2, hl u hu]; simp
  · apply subsingleton_H1_of_torus_unitriangular ℓ (by omega) hGH hind hG
    intro c hc h0
    obtain ⟨d, -, hd⟩ := equivariant_cocycle_eq_coboundary_diagonal hK hm (fun g hg => hGH hg.1) c hc (by
      intro t ht u v hv
      have : v = ⟨t.1, hGH t.2⟩ * u * ⟨t.1, hGH t.2⟩⁻¹ := Subtype.ext hv
      rw [this]
      exact cocycle_conj₄ _ hc (h0 ⟨t, hGH t.2⟩ ⟨t.2, ht⟩) (h0 _ (inv_mem (⟨t.2, ht⟩ : t.1 ∈ Tsub G))) u)
    exact ⟨_, hd⟩

theorem H1_transport {H H' V : Type} [Group H] [Group H'] [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) (ρ' : Representation k H' V) (e : H' ≃* H) (A B : V →ₗ[k] V)
    (hBA : ∀ v, B (A v) = v) (hA : ∀ g v, A (ρ (e g) v) = ρ' g (A v))
    (hB : ∀ g v, B (ρ' g v) = ρ (e g) (B v))
    (h : Subsingleton (groupCohomology.H1 (Rep.of ρ'))) :
    Subsingleton (groupCohomology.H1 (Rep.of ρ)) := by
  refine ⟨fun a b => ?_⟩
  have : ∀ a : groupCohomology.H1 (Rep.of ρ), a = 0 := by
    intro a
    induction a using groupCohomology.H1_induction_on with
    | h x =>
      rw [groupCohomology.H1π_eq_zero_iff]
      have hx : ∀ g h, x (g * h) = ρ g (x h) + x g := (groupCohomology.mem_cocycles₁_iff _).1 x.2
      let y : groupCohomology.cocycles₁ (Rep.of ρ') := ⟨fun g => A (x (e g)),
        (groupCohomology.mem_cocycles₁_iff _).2 fun g h => by
          change A _ = ρ' g _ + _
          rw [map_mul, hx, map_add, hA]⟩
      obtain ⟨z, hz⟩ := (groupCohomology.H1π_eq_zero_iff y).1 (Subsingleton.elim _ _)
      refine ⟨B z, funext fun g => ?_⟩
      have h1 : ρ' (e.symm g) z - z = A (x (e (e.symm g))) := congrFun hz (e.symm g)
      have h2 := congrArg B h1
      rw [map_sub, hB, hBA, e.apply_symm_apply] at h2
      exact h2
  rw [this a, this b]

variable {ℓ f : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem Setting.root (S : Setting ℓ f m k) (su : Bool) : ∃ F X,
    RootData (H0 su m (iterateFrobenius k ℓ f)) F X ∧ R5 (H0 su m (iterateFrobenius k ℓ f)) F X := by
  cases su
  · exact ⟨_, _, rootSL, rootSubgroup_data_specialLinear S⟩
  · exact ⟨_, _, rootSU S, rootSubgroup_data_specialUnitary S⟩

theorem Setting.finite (S : Setting ℓ f m k) (su : Bool) :
    Finite (H0 su m (iterateFrobenius k ℓ f)) := by
  have hf := S.f_pos
  obtain ⟨n, hn, h⟩ : ∃ n ≠ 0, ∀ g ∈ H0 su m (iterateFrobenius k ℓ f), ∀ a b,
      (g : Mat m k) a b ∈ FrobeniusFixedSubfield₂ k ℓ n := by
    cases su
    · exact ⟨f, hf, fun g hg => (mem_specialLinear_iff.1 hg).2⟩
    · exact ⟨2 * f, by omega, fun g hg => specialUnitary_entry_mem_frobeniusFixedSubfield hg⟩
  have := (Fq_finite_and_card_le_pow (k := k) (ℓ := ℓ) hn).1
  refine Finite.of_injective (fun (g : H0 su m (iterateFrobenius k ℓ f)) a b =>
    (⟨(g.1 : Mat m k) a b, h g.1 g.2 a b⟩ : FrobeniusFixedSubfield₂ k ℓ n)) fun g g' e => ?_
  ext a b
  exact congrArg Subtype.val (congrFun (congrFun e a) b)

theorem rev_mem (su : Bool) (φ : k →+* k) {u : GL (Fin m) k} (hu : u ∈ H0 su m φ) :
    ∃ v ∈ H0 su m φ, (∀ a b, (v : Mat m k) a b = (u : Mat m k) a.rev b.rev) ∧
      ∀ a b, ((v⁻¹ : GL (Fin m) k) : Mat m k) a b = ((u⁻¹ : GL (Fin m) k) : Mat m k) a.rev b.rev := by
  let J : GL (Fin m) k := ⟨antidiagonalOnes m k, antidiagonalOnes m k, antidiagonalOnes_mul_self, antidiagonalOnes_mul_self⟩
  have h1 : ∀ w : GL (Fin m) k, ∀ a b,
      ((J * w * J⁻¹ : GL (Fin m) k) : Mat m k) a b = (w : Mat m k) a.rev b.rev := fun w a b => by
    change (antidiagonalOnes m k * w * antidiagonalOnes m k) a b = _
    rw [mul_antidiagonalOnes, antidiagonalOnes_mul]
  refine ⟨J * u * J⁻¹, ?_, h1 u, fun a b => by rw [← h1]; simp [mul_assoc]⟩
  cases su
  · refine ⟨by rw [Units.val_mul, Units.val_mul, det_units_conj]; exact hu.1, ?_⟩
    ext a b
    rw [map_apply, h1]
    exact congrFun (congrFun hu.2 _) _
  · apply mem_twistedSpecialUnitaryGroup_of_conj_mem φ J⁻¹ (antidiagonalOnes m k) (antidiagonalOnes m k)
    · change ((antidiagonalOnes m k).map φ)ᵀ * antidiagonalOnes m k * antidiagonalOnes m k = _
      rw [mul_assoc, antidiagonalOnes_mul_self, mul_one]
      ext i j; simp [antidiagonalOnes, apply_ite φ, eq_comm (a := i), Fin.rev_eq_iff]
    · have hu' : u ∈ TwistedSpecialUnitaryGroup φ (antidiagonalOnes m k) := hu
      simpa [mul_assoc] using hu'

theorem Setting.goodSpan (S : Setting ℓ f m k) (su : Bool) :
    GoodSpan (H0 su m (iterateFrobenius k ℓ f)) := by
  obtain ⟨F, X, R, -⟩ := S.root su
  have hU : ∀ u : GL (Fin m) k, IsUpperUnitriangularElement u → ∀ j, ((u⁻¹ : GL (Fin m) k) : Mat m k) j j ≠ 0 := by
    intro u hu j
    rw [(isUpperUnitriangular_iff_sub_one_mem.2 (inv_sub_one le_rfl (isUpperUnitriangular_iff_sub_one_mem.1 hu))).2 j]; exact one_ne_zero
  apply goodSpan_of
  · intro a b c d hab h
    exact (S.weights su (Nat.pos_of_ne_zero S.f_pos) hab fun t ht => by
      rw [pow_zero, pow_one]; exact DFunLike.congr_fun h ⟨t, ht⟩).2
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨u, h1, h2, h3⟩ := R.upper j.rev i.rev (Fin.rev_lt_rev.2 h)
      obtain ⟨v, h4, h5, h6⟩ := rev_mem su _ h1
      exact ⟨v, h4, by rwa [h5], by rw [h6]; exact hU u h2 _⟩
    · obtain ⟨u, h1, h2, h3⟩ := R.upper j i h
      exact ⟨u, h1, h3, hU u h2 _⟩

end ResidualImage
end
section
namespace ResidualImage
open Matrix

section
variable {k : Type} [Field k] {m ℓ f : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

theorem Setting.core (S : Setting ℓ f m k) (su : Bool) (P : GL (Fin m) k)
    (H : Subgroup (GL (Fin m) k)) [Finite H]
    (hle : (H0 su m (iterateFrobenius k ℓ f)).map (MulAut.conj P).toMonoidHom ≤ H)
    (hind : ¬ ℓ ∣ ((H0 su m (iterateFrobenius k ℓ f)).map (MulAut.conj P).toMonoidHom).relIndex H) :
    Adequate H ∧ SemisimpleSpan H := by
  obtain ⟨F, X, R, R5⟩ := S.root su
  have hsp := (S.goodSpan su).conj P hle
  let H' : Subgroup (GL (Fin m) k) := H.comap (MulAut.conj P).toMonoidHom
  have hH : H'.map (MulAut.conj P).toMonoidHom = H :=
    Subgroup.map_comap_eq_self_of_surjective (MulAut.conj P).surjective H
  let e : H' ≃* H :=
    { toFun := fun g => ⟨P * g.1 * P⁻¹, g.2⟩
      invFun := fun g => ⟨P⁻¹ * g.1 * P, by
        change P * (P⁻¹ * g.1 * P) * P⁻¹ ∈ H
        simp [mul_assoc]⟩
      left_inv := fun g => by ext1; simp [mul_assoc]
      right_inv := fun g => by ext1; simp [mul_assoc]
      map_mul' := fun g h => by ext1; simp [mul_assoc] }
  have : Finite H' := Finite.of_equiv _ e.symm.toEquiv
  rw [← hH, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj P).injective] at hind
  obtain ⟨h1, h2⟩ := H1_pair ℓ (by have := S.hm; omega) (Subgroup.map_le_iff_le_comap.1 hle) hind
    R.simple (R.keyHom R5)
  refine ⟨⟨inferInstance, ?_, ?_, hsp.traceCond⟩, hsp.semisimpleSpan⟩
  · exact H1_transport (Representation.trivial k H k) _ e LinearMap.id LinearMap.id
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h1
  · have he : ∀ g, (e g).1 = P * g.1 * P⁻¹ := fun _ => rfl
    refine H1_transport (adModScalars H) _ e (adModScalars ⊤ ⟨P⁻¹, trivial⟩) (adModScalars ⊤ ⟨P, trivial⟩) ?_ ?_ ?_ h2
    · intro v
      induction v using Submodule.Quotient.induction_on with
      | H v => simp only [adModScalars_mk, inv_inv, ← mul_assoc, Units.mul_inv, one_mul,
          Units.mul_inv_cancel_right]
    · intro g v
      induction v using Submodule.Quotient.induction_on with
      | H v => simp only [adModScalars_mk, he, inv_inv, _root_.mul_inv_rev, Units.val_mul, ← mul_assoc,
          Units.inv_mul, one_mul, Units.inv_mul_cancel_right]
    · intro g v
      induction v using Submodule.Quotient.induction_on with
      | H v => simp only [adModScalars_mk, he, inv_inv, _root_.mul_inv_rev, Units.val_mul, ← mul_assoc,
          Units.inv_mul_cancel_right]
end

theorem lemma82 : AdequacyOfSpecialLinearOrUnitary := by
  intro ℓ f m _ k _ _ S G hG P H hH hle hind
  rcases hG with rfl | rfl | rfl
  · exact S.core false P H hle hind
  · obtain ⟨Q, hQ⟩ := S.twistedSpecialUnitaryGroup_one_eq_map_conj
    have e : (TwistedSpecialUnitaryGroup (iterateFrobenius k ℓ f) 1).map (MulAut.conj P).toMonoidHom =
        (H0 true m (iterateFrobenius k ℓ f)).map (MulAut.conj (P * Q)).toMonoidHom := by
      rw [hQ, Subgroup.map_map, map_mul]; rfl
    rw [e] at hle hind
    exact S.core true (P * Q) H hle hind
  · exact S.core true P H hle hind

theorem indexU : UnipotentIndexCoprime := by
  intro ℓ f m _ k _ _ S su U hU
  obtain rfl : U = UnitriangularSubgroup₃ _ := Subgroup.ext hU
  obtain ⟨F, X, R, -⟩ := S.root su
  have := S.finite su
  exact ⟨this, index_U ℓ (by have := S.hm; omega) R.simple⟩

theorem frattiniU : FrattiniUnipotentHomFactorsSuperdiagonal := by
  classical
  intro ℓ f m _ k _ _ S su U hU ψ hψ u hu
  obtain rfl : U = UnitriangularSubgroup₃ _ := Subgroup.ext hU
  obtain ⟨F, X, R, -⟩ := S.root su
  have := R.frattini (ψ := fun g => if h : g ∈ UnitriangularSubgroup₃ _ then ψ ⟨g, h⟩ else 0) (by
    intro u hu v hv
    simp only [dif_pos hu, dif_pos hv, dif_pos (mul_mem hu hv)]
    exact hψ ⟨u, hu⟩ ⟨v, hv⟩) u.1 u.2.1 (by
    intro a b hab
    by_cases e : (b : ℕ) = a + 1
    · rw [Matrix.sub_apply, hu a b e, one_apply_ne (by rintro rfl; omega), sub_zero]
    · exact isUpperUnitriangular_iff_sub_one_mem.1 u.2.2 a b (by omega))
  simpa only [dif_pos u.2] using this

theorem torusEquivariantUnipotentHom_holds : TorusEquivariantUnipotentHom := by
  classical
  intro ℓ f m _ k _ _ S su U hU c d ψ hψ hT
  obtain rfl : U = UnitriangularSubgroup₃ _ := Subgroup.ext hU
  obtain ⟨F, X, R, R5⟩ := S.root su
  obtain ⟨lam, hl⟩ := R.keyHom R5 c d (fun g => if h : g ∈ UnitriangularSubgroup₃ _ then ψ ⟨g, h⟩ else 0) (by
    intro u hu v hv
    simp only [dif_pos hu, dif_pos hv, dif_pos (mul_mem hu hv)]
    exact hψ ⟨u, hu⟩ ⟨v, hv⟩) (by
    intro t ht u hu
    simp only [dif_pos hu, dif_pos (torus_conj_mem_unitriangularSubgroup ht hu)]
    exact hT t ht.1 ht.2 _ _ rfl)
  exact ⟨lam, fun u => by simpa only [dif_pos u.2] using hl u.1 u.2⟩

theorem countZ : InvariantCocycleDimBound := by
  intro ℓ f m _ k _ _ S su U hU Z hZ
  obtain rfl : U = UnitriangularSubgroup₃ _ := Subgroup.ext hU
  obtain ⟨F, X, R, R5⟩ := S.root su
  have hm := S.hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let D : (Fin n → k) →ₗ[k] Mat (n + 1) k ⧸ scalars (n + 1) k :=
    (scalars (n + 1) k).mkQ ∘ₗ diagonalLinearMap (Fin (n + 1)) k k ∘ₗ
      (Fin.consLinearEquiv k (fun _ : Fin (n + 1) => k)).toLinearMap ∘ₗ LinearMap.inr k k _
  let L : (Fin n → k) →ₗ[k] (UnitriangularSubgroup₃ (H0 su (n + 1) (iterateFrobenius k ℓ f)) →
      Mat (n + 1) k ⧸ scalars (n + 1) k) := LinearMap.pi fun u => adModScalars _ u ∘ₗ D - D
  have : Z ≤ LinearMap.range L := by
    intro c hc
    obtain ⟨h1, h2⟩ := (hZ c).1 hc
    obtain ⟨d, hd, hd'⟩ := equivariant_cocycle_eq_coboundary_diagonal (R.keyHom R5) (by omega) le_rfl c h1 h2
    refine ⟨Fin.tail d, funext fun u => ?_⟩
    have e : D (Fin.tail d) = Submodule.Quotient.mk (diagonal d) := by
      change Submodule.Quotient.mk (diagonal (Fin.cons 0 (Fin.tail d))) = _
      rw [← hd]
      exact congrArg (fun x => Submodule.Quotient.mk (diagonal x)) (Fin.cons_self_tail d)
    rw [hd' u u.2, ← e]; rfl
  refine (Submodule.rank_mono this).trans ((rank_range_le L).trans ?_)
  simp

theorem all : AdequacyOfSpecialLinearOrUnitary ∧ SpanSuffices ∧ RootCongruenceForcesZero ∧ FiniteTorusCharacters ∧ UnipotentIndexCoprime ∧ FrattiniUnipotentHomFactorsSuperdiagonal ∧ TorusEquivariantUnipotentHom ∧ InvariantCocycleDimBound :=
  ⟨lemma82, spanSuffices, star, finiteTorusCharacters_holds, indexU, frattiniU, torusEquivariantUnipotentHom_holds, countZ⟩

end ResidualImage
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace GaloisComparison

theorem cob_of_H1 {k H V : Type} [Field k] [Group H] [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) (h : Subsingleton (groupCohomology.H1 (Rep.of ρ))) (c : H → V)
    (hc : ∀ g h, c (g * h) = ρ g (c h) + c g) : ∃ v, ∀ g, c g = ρ g v - v := by
  let y : groupCohomology.cocycles₁ (Rep.of ρ) := ⟨c, (groupCohomology.mem_cocycles₁_iff _).2 hc⟩
  obtain ⟨z, hz⟩ := (groupCohomology.H1π_eq_zero_iff y).1 (Subsingleton.elim _ _)
  exact ⟨z, fun g => (congrFun hz g).symm⟩

theorem not_dvd_order {k : Type} [Field k] {m l : ℕ} [Fact l.Prime] [CharP k l]
    (σ : GL (Fin m) k) (ho : orderOf σ ≠ 0)
    (hs : Module.End.IsSemisimple (Matrix.toLin' σ.val)) : ¬ l ∣ orderOf σ := by
  rintro ⟨n, hn⟩
  have hl : l.Prime := Fact.out
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact ho (by simpa using hn))
  let f : Module.End k (Fin m → k) := Matrix.toLin' σ.val
  have hp : ∀ j : ℕ, f ^ j = Matrix.toLin' (σ ^ j).val := fun j => by
    simp [f, Matrix.toLin'_pow]
  have h1 : Module.End.IsSemisimple (f ^ n - 1) := by
    have := hs.aeval (Polynomial.X ^ n - 1)
    simpa using this
  have hσ : σ ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hn
    exact hl.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right hn.symm)
  have : Nontrivial (Module.End k (Fin m → k)) := by
    refine ⟨f, 1, fun e => hσ (Units.ext (Matrix.toLin'.injective ?_))⟩
    simpa [f, Module.End.one_eq_id] using e
  have : CharP (Module.End k (Fin m → k)) l :=
    charP_of_injective_algebraMap (algebraMap k _).injective l
  have h2 : IsNilpotent (f ^ n - 1) := ⟨l, by
    rw [sub_pow_char_of_commute _ (Commute.one_right _), ← pow_mul, mul_comm, ← hn, hp,
      pow_orderOf_eq_one]
    simp [Module.End.one_eq_id]⟩
  have h3 := Module.End.eq_zero_of_isNilpotent_isSemisimple h2 h1
  rw [sub_eq_zero, hp] at h3
  have h4 : σ ^ n = 1 := Units.ext (Matrix.toLin'.injective (by
    rw [h3]; simp [Module.End.one_eq_id]))
  have := Nat.le_of_dvd hn0 (orderOf_dvd_of_pow_eq_one h4)
  have := hl.two_le
  rw [hn] at *
  nlinarith

theorem adequate_of {m l : ℕ} [Fact l.Prime] (H : Subgroup (GL (Fin m) (kl l)))
    (h : ResidualImage.Adequate H) : AutomorphyLiftingStatement.Adequate (H : Set (GL (Fin m) (kl l))) := by
  obtain ⟨hf, h1, h2, h3⟩ := h
  refine ⟨fun c hc g hg => ?_, fun c hc => ?_, fun V hV hst hmin => ?_⟩
  · obtain ⟨v, hv⟩ := cob_of_H1 (Representation.trivial (kl l) H (kl l)) h1 (fun x => c x)
      fun x y => by simpa [add_comm] using hc x x.2 y y.2
    simpa using hv ⟨g, hg⟩
  · obtain ⟨v, hv⟩ := cob_of_H1 (ResidualImage.adModScalars H) h2 (fun x => Submodule.Quotient.mk (c x))
      fun x y => by
        obtain ⟨a, ha⟩ := hc x x.2 y y.2
        rw [ResidualImage.adModScalars_mk, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
        rw [Subgroup.coe_mul, ha]; abel
    induction v using Submodule.Quotient.induction_on with
    | H X =>
      refine ⟨X, fun g hg => ?_⟩
      have := hv ⟨g, hg⟩
      rw [ResidualImage.adModScalars_mk, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq] at this
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
      exact ⟨a, by rw [ha]; abel⟩
  · have had : ∀ (g : H) x, ResidualImage.ad H g x = g.1.val * x * g.1⁻¹.val := fun g x => by
      simp [ResidualImage.ad, mul_assoc]
    let W : Subrepresentation (ResidualImage.ad H) := ⟨V, fun g x hx => had g x ▸ hst g g.2 x hx⟩
    have hb : ∀ U : Subrepresentation (ResidualImage.ad H), U = ⊥ ↔ U.toSubmodule = ⊥ := fun U =>
      ⟨fun e => e ▸ rfl, fun e => Subrepresentation.toSubmodule_injective e⟩
    have hW : IsAtom W := ⟨fun e => hV ((hb W).1 e), fun U hU => by
      rcases hmin U.toSubmodule hU.le (fun g hg x hx =>
        had ⟨g, hg⟩ x ▸ U.apply_mem_toSubmodule ⟨g, hg⟩ hx) with e | e
      · exact (hb U).2 e
      · exact absurd (Subrepresentation.toSubmodule_injective e) hU.ne⟩
    obtain ⟨σ, hσ, hs, α, -, e, ⟨e1, e2, e3⟩, w, hw, ht⟩ := h3 W hW
    have ho : orderOf σ ≠ 0 := by
      rw [show orderOf σ = orderOf (⟨σ, hσ⟩ : H) from Subgroup.orderOf_coe (⟨σ, hσ⟩ : H)]
      exact (orderOf_pos _).ne'
    have e4 : σ.val * e = α • e := Matrix.ext_iff_mulVec.2 fun v => by
      rw [← Matrix.mulVec_mulVec, (e3 _).1 (by rw [Matrix.mulVec_mulVec, e1]), Matrix.smul_mulVec]
    exact ⟨σ, hσ, not_dvd_order σ ho hs, α, e, e1, e4, e2.trans e4, fun v hv => (e3 v).2 hv,
      w, hw, ht⟩

theorem irr_of_span {k : Type} [Field k] {m : ℕ} (H : Subgroup (GL (Fin m) k))
    (h : ResidualImage.SemisimpleSpan H) (V : Submodule k (Fin m → k))
    (hV : ∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have hall : ∀ X : Matrix (Fin m) (Fin m) k, ∀ v ∈ V, X *ᵥ v ∈ V := fun X v hv => by
    have hX : X ∈ Submodule.span k _ := h ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨σ, hσ, rfl, -⟩ := hx; exact hV σ hσ v hv
    | zero => simp
    | add x y _ _ a b => rw [Matrix.add_mulVec]; exact V.add_mem a b
    | smul a x _ b => rw [Matrix.smul_mulVec]; exact V.smul_mem a b
  refine or_iff_not_imp_left.2 fun hb => eq_top_iff.2 fun w _ => ?_
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff V).1 hb
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hi : v i ≠ 0 := hi
  have := hall (Matrix.of fun a b => if b = i then w a / v i else 0) v hv
  convert this using 1
  ext a
  simp [Matrix.mulVec, dotProduct, hi]

theorem link92 : AdequacyOfLargeImage := by
  intro m W J hm h D F K Kt a1 a2 a3 a4 a5 a6 a7 π hπ l _ ι
  obtain ⟨f, N₀, H, X, hq, hN, hH, hle, hind⟩ := h D F K Kt a1 a2 a3 a4 a5 a6 a7 π hπ l ι
  have S : ResidualImage.Setting l f m (kl l) := by
    let _ : Algebra (ZMod l) (kl l) := ZMod.algebra _ _
    exact ⟨hm, hq, ⟨(IsAlgClosed.lift : GaloisField l (2 * f) →ₐ[ZMod l] kl l).toRingHom⟩⟩
  have hfN : Finite N₀ := by
    rcases hN with rfl | rfl
    · exact S.finite false
    · obtain ⟨Q, hQ⟩ := S.twistedSpecialUnitaryGroup_one_eq_map_conj
      have : Finite (ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) (ResidualImage.antidiagonalOnes m (kl l))) := S.finite true
      rw [hQ]
      exact Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have hfM : Finite (N₀.map (MulAut.conj X).toMonoidHom) :=
    Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have hfH : Finite H := by
    refine (Subgroup.finite_iff_finite_and_finiteIndex
      ((N₀.map (MulAut.conj X).toMonoidHom).subgroupOf H)).2 ⟨?_, ⟨fun e => hind ?_⟩⟩
    · exact Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe hle).symm.toEquiv
    · rw [Subgroup.relIndex, e]; exact dvd_zero _
  obtain ⟨h1, h2⟩ := ResidualImage.lemma82 l f m (kl l) S N₀ (hN.imp_right .inl) X H hfH hle hind
  refine ⟨fun V hV => irr_of_span H h2 V fun g hg v hv => ?_, hH ▸ adequate_of H h1⟩
  have : g ∈ (H : Set (GL (Fin m) (kl l))) := hg
  rw [hH] at this
  obtain ⟨x, hx, rfl⟩ := this
  exact hV x hx v hv

end GaloisComparison
end
