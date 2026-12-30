import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.Primitives

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace C
variable {q n g : ℕ} [Fact q.Prime] {κ : Type} {Y : Amb q n g κ}

theorem up {V : Subring Y.A} {x : Y.A} {a b : ℕ} (h : q ^ a * x ∈ V) (k : a ≤ b) : q ^ b * x ∈ V := by
  rw [← Nat.sub_add_cancel k, pow_add, mul_assoc]
  exact mul_mem (pow_mem (natCast_mem _ _) _) h
def SubringInvertingQ (V : Subring Y.A) : Subring Y.A where
  carrier := {x | ∃ N : ℕ, q ^ N * x ∈ V}
  mul_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem h k⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by rw [mul_add]; exact add_mem (up h (by omega)) (up k (by omega))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨a, by rw [mul_neg]; exact neg_mem h⟩
theorem toQ {V : Subring Y.A} {x} (h : x ∈ V) : x ∈ SubringInvertingQ V := ⟨0, by simpa using h⟩
theorem subringInvertingQ_mono {V W : Subring Y.A} (k : V ≤ W) : SubringInvertingQ V ≤ SubringInvertingQ W := fun _ ⟨a, h⟩ => ⟨a, k h⟩
theorem uni {α : Type} [Fintype α] {V : α → Subring Y.A} {x : α → Y.A} (h : ∀ a, x a ∈ SubringInvertingQ (V a)) : ∃ M : ℕ, ∀ a, q ^ M * x a ∈ V a := by
  choose N hN using h
  exact ⟨∑ a, N a, fun a => up (hN a) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩
theorem prime_pow_mul_primeInv_pow_mul (m : ℕ) (x : Y.A) : q ^ m * (iq Y ^ m * x) = x := by rw [← mul_assoc, ← mul_pow, mul_comm _ (iq Y), primeInv_mul_prime, one_pow, one_mul]

variable [Fintype κ] (h : Y.Ok)
include h
theorem characterization_by_components {s i} (hi : i ∈ s) {x} : x ∈ Y.PQ s ↔ x ∈ SubringInvertingQ (P Y s) := exists_congr fun _ => P0_one h hi
theorem mem_inverting_chartRing_of_derivation_eq_zero {s i} (hi : i ∈ s) {x} (hx : x ∈ SubringInvertingQ (P Y s)) (z : ∀ k, Y.X.d (wi k) x = 0) : x ∈ SubringInvertingQ (Y.X.B s) :=
  hx.imp fun N k => (h.sat.2 s ⟨i, hi⟩).2.2 _ (stableSubring_le_extendedChartRing h s k) fun l => by rw [d_q, z, mul_zero]
theorem dQ {s x} (hx : x ∈ SubringInvertingQ (P Y s)) (t) : Y.X.d t x ∈ SubringInvertingQ (P Y s) := hx.imp fun N k => d_q _ N x ▸ dP h k t
theorem dL {x} (hx : x ∈ SubringInvertingQ Y.X.L) (t) : Y.X.d t x = 0 :=
  hx.elim fun N k => prime_pow_mul_left_cancel₂ (m := N) (by rw [← d_q, h.rules.1.base.1 t _ k, mul_zero])
theorem phQ {s i} (hi : i ∈ s) (k) : Y.X.ph i k ∈ SubringInvertingQ (P Y s) := ⟨1, P_of h (up (a := 0) (by simpa using pG h hi k) zero_le_one) fun l => by
  have := (scaled_primitive_norm_le h hi 1).2.2 l k
  rw [Int.cast_one, one_mul] at this
  rw [pow_one, this]; split_ifs; exacts [one_mem _, zero_mem _]⟩
theorem derivation_sum_mul_primitive_of_const (a : Fin g → Y.A) (i k) (ha : ∀ l, Y.X.d (wi k) (a l) = 0) : Y.X.d (wi k) (∑ l, a l * Y.X.ph i l) = -a k := by
  simp only [map_sum, Derivation.leibniz, ha, (h.rules.1.dph i k _).1, smul_eq_mul, mul_ite, mul_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_neg, mul_one]
theorem inverting_baseRing_le_inverting_stableSubring (s) : SubringInvertingQ Y.X.L ≤ SubringInvertingQ (P Y s) := subringInvertingQ_mono ((baseRing_le_chartRing₃ h s).trans (C.chartRing_le_stableSubring h s))
theorem lin (i) (c : Fin g → Y.A) (hc : ∀ l, c l ∈ Y.X.L) : ∑ l, c l * Y.X.ph i l ∈ SubringInvertingQ (P Y {i}) :=
  sum_mem fun l _ => mul_mem (inverting_baseRing_le_inverting_stableSubring h _ (toQ (hc l))) (phQ h (Set.mem_singleton i) l)
theorem glob {x : Y.A} (hx : ∀ i, x ∈ SubringInvertingQ (P Y {i})) (hd : ∀ k, Y.X.d (wi k) x ∈ Y.X.L) : x ∈ SubringInvertingQ Y.X.L := by
  obtain ⟨h0, -, i1, -⟩ := h.rules.2.2
  obtain ⟨K, hK⟩ := uni (V := fun i => Y.X.B {i}) (x := fun i => x + ∑ l, Y.X.d (wi l) x * Y.X.ph i l) fun i =>
    mem_inverting_chartRing_of_derivation_eq_zero h (Set.mem_singleton i) (add_mem (hx i) (lin h i _ hd)) fun k => by
      rw [map_add, derivation_sum_mul_primitive_of_const h _ _ _ fun l => h.rules.1.base.1 _ _ (hd l), add_neg_cancel]
  simp only [mul_add, Finset.mul_sum, ← mul_assoc] at hK
  have z := i1 (fun l => ⟨_, mul_mem (pow_mem (natCast_mem _ q) K) (hd l)⟩) (q ^ K * x) hK
  have z' : ∀ l, (q : Y.A) ^ K * Y.X.d (wi l) x = 0 := fun l => congrArg Subtype.val (congrFun z l)
  exact ⟨K, h0 _ (by simpa only [z', zero_mul, Finset.sum_const_zero, add_zero] using hK)⟩
theorem skew (m : Fin g → Fin g → Y.A) (hm : ∀ k l, m k l ∈ Y.X.L) (sk : ∀ k l, m k l = -m l k) (v : κ → Y.A) (hv : ∀ i j, v i - v j ∈ SubringInvertingQ (P Y {i, j}))
    (dv : ∀ i j k, Y.X.d (wi k) (v i - v j) = ∑ l, m k l * (Y.X.ph i l - Y.X.ph j l)) (k l) : m k l = 0 := by
  obtain ⟨M, hM⟩ := uni (V := fun x : κ × κ => Y.X.B {x.1, x.2})
    (x := fun x => v x.1 - v x.2 + ∑ k, (∑ l, m k l * (Y.X.ph x.1 l - Y.X.ph x.2 l)) * Y.X.ph x.1 k) fun ⟨i, j⟩ => by
    refine mem_inverting_chartRing_of_derivation_eq_zero h (Set.mem_insert i _) (add_mem (hv i j) (sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (inverting_baseRing_le_inverting_stableSubring h _ (toQ (hm _ _)))
      (sub_mem (phQ h (by simp) l) (phQ h (by simp) l))) (phQ h (by simp) k))) fun k => ?_
    rw [map_add, dv, derivation_sum_mul_primitive_of_const h _ _ _ fun l => by
      simp only [mul_sub, Finset.sum_sub_distrib, map_sub, derivation_sum_mul_primitive_of_const h _ _ _ fun _ => h.rules.1.base.1 _ _ (hm _ _), sub_self], add_neg_cancel]
  have := h.rules.2.2.2.2.2 (of fun k l => ⟨_, mul_mem (pow_mem (natCast_mem _ q) M) (hm k l)⟩) (fun i => q ^ M * v i)
    (Matrix.ext fun k l => Subtype.ext (show _ * _ = -(_ * _) by rw [sk, mul_neg])) fun i j => by
      convert hM (i, j) using 1
      simp only [mul_add, ← mul_sub, Finset.mul_sum, Finset.sum_mul, of_apply]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact prime_pow_mul_left_cancel₂ (m := M) ((congrArg Subtype.val (congrFun (congrFun this k) l)).trans (mul_zero _).symm)
theorem cup0 (N : Mx g Y.A) (f : κ → Fin (g + g) → Y.A) (v : κ → Y.A) (hN : ∀ s t, N s t ∈ Y.X.L) (fP : ∀ i s, f i s ∈ SubringInvertingQ (P Y {i}))
    (fw : ∀ i k, f i (wi k) = 0) (df : ∀ i s t, Y.X.d s (f i t) - Y.X.d t (f i s) = N s t) (hv : ∀ i j, v i - v j ∈ SubringInvertingQ (P Y {i, j}))
    (dv : ∀ i j s, f i s - f j s = Y.X.d s (v i - v j)) (s t) : N s t = 0 := by
  obtain ⟨o⟩ := h.rules.1.coc.1
  obtain ⟨M, hM⟩ := uni (V := fun x : κ × κ => Y.X.B {x.1, x.2}) (x := fun x => v x.1 - v x.2) fun ⟨i, j⟩ =>
    mem_inverting_chartRing_of_derivation_eq_zero h (Set.mem_insert i _) (hv i j) fun k => by rw [← dv, fw, fw, sub_self]
  obtain ⟨a, e, hb⟩ := h.rules.2.2.2.1 (fun i => q ^ M * v i) fun i j => by rw [← mul_sub]; exact hM (i, j)
  obtain ⟨Γ, e0⟩ : ∃ Γ : _ → Y.A, ∀ s, Γ s = q ^ M * f o s - Y.X.d s (q ^ M * v o - e) := ⟨_, fun _ => rfl⟩
  have hΓ : ∀ i s, Γ s = q ^ M * f i s - Y.X.d s ((q ^ M * v i - e - ∑ k, a k * Y.X.ph i k) + ∑ k, a k * Y.X.ph i k) := fun i s => by
    have := dv o i s
    rw [map_sub] at this
    rw [e0, sub_add_cancel, map_sub, map_sub, d_q, d_q]
    linear_combination (q ^ M : Y.A) * this
  have dΓ : ∀ s t, Y.X.d s (Γ t) - Y.X.d t (Γ s) = q ^ M * N s t := fun s t => by
    rw [e0, e0, map_sub, map_sub (Y.X.d t) (_ * f o s), h.rules.1.com.1 s t, d_q, d_q, ← df o]; ring
  have qM : ∀ V : Subring Y.A, (q : Y.A) ^ M ∈ V := fun V => pow_mem (natCast_mem _ _) _
  have Γw : ∀ k, Γ (wi k) ∈ SubringInvertingQ Y.X.L := fun k => by
    rw [hΓ o, map_add, fw, dwB h (hb o), derivation_sum_mul_primitive_of_const h _ _ _ fun l => h.rules.1.base.1 _ _ (a l).2, mul_zero, zero_add, zero_sub, neg_neg]
    exact toQ (a k).2
  have all : ∀ s, Γ s ∈ SubringInvertingQ Y.X.L := fun s => glob h (fun i => by
    rw [hΓ i]
    exact sub_mem (mul_mem (qM _) (fP _ _)) (dQ h (add_mem (toQ (C.chartRing_le_stableSubring h _ (hb i))) (lin h i _ fun l => (a l).2)) s)) fun k => by
    have := dΓ (wi k) s
    rw [dL h (Γw k), sub_zero] at this
    rw [this]
    exact mul_mem (qM _) (hN _ _)
  have := dΓ s t
  rw [dL h (all _), dL h (all _), sub_zero] at this
  exact prime_pow_mul_left_cancel₂ (this.symm.trans (mul_zero _).symm)
end C
open C

theorem cupRow_of : CupRow := by
  intro q n n' g _ κ _ Y _ h _ N f v hN H
  obtain ⟨o⟩ := h.rules.1.coc.1
  have sk : ∀ s t, N s t = -N t s := fun s t => by rw [← (H o s).2.1 t, ← (H o t).2.1 s, neg_sub]
  have fP : ∀ i s, f i s ∈ SubringInvertingQ (P Y {i}) := fun i s => (characterization_by_components h (Set.mem_singleton i)).1 (H i s).1
  have ex : ∀ i, ∃ p ∈ Y.PQ {i}, ∀ k, Y.X.d (wi k) p = f i (wi k) + f i (wi k) - ∑ l, N (wi k) (wi l) * Y.X.ph i l := fun i =>
    (pdRow_of q n n g κ Y Y h h {i} ⟨i, rfl⟩).2.2 _
      (fun k => (characterization_by_components h (Set.mem_singleton i)).2 (sub_mem (add_mem (fP _ _) (fP _ _)) (C.lin h i _ fun _ => hN _ _))) fun k l => by
      simp only [map_sub, map_add, derivation_sum_mul_primitive_of_const h _ i _ fun _ => h.rules.1.base.1 _ _ (hN _ _)]
      linear_combination 2 * (H i (wi k)).2.1 (wi l) + sk (wi k) (wi l)
  choose p pP dp using ex
  replace pP := fun i => (characterization_by_components h (Set.mem_singleton i)).1 (pP i)
  ext s₀ t₀
  have hv : ∀ i j, v i + v i - p i - (v j + v j - p j) ∈ SubringInvertingQ (P Y {i, j}) := fun i j => by
    have vP := (characterization_by_components h (Set.mem_insert i _)).1 ((H i s₀).2.2 j).1
    rw [show v i + v i - p i - (v j + v j - p j) = v i - v j + (v i - v j) - (p i - p j) by ring]
    exact sub_mem (add_mem vP vP) (sub_mem (subringInvertingQ_mono (PP h (by simp)) (pP i)) (subringInvertingQ_mono (PP h (by simp)) (pP j)))
  have dv : ∀ i j s, f i s + f i s - Y.X.d s (p i) - (f j s + f j s - Y.X.d s (p j)) = Y.X.d s (v i + v i - p i - (v j + v j - p j)) := fun i j s => by
    have := ((H i s).2.2 j).2
    simp only [map_sub, map_add] at this ⊢
    linear_combination (2 : Y.A) * this
  have n0 := skew h (fun k l => N (wi k) (wi l)) (fun _ _ => hN _ _) (fun _ _ => sk _ _) _ hv fun i j k => by
    simp only [← dv, dp, mul_sub, Finset.sum_sub_distrib, sub_sub_cancel]
  have := cup0 h (N + N) (fun i s => f i s + f i s - Y.X.d s (p i)) _ (fun _ _ => add_mem (hN _ _) (hN _ _))
    (fun i s => sub_mem (add_mem (fP _ _) (fP _ _)) (dQ h (pP i) s)) (fun i k => by simp only [dp, n0, zero_mul, Finset.sum_const_zero, sub_zero, sub_self])
    (fun i s t => by
      simp only [map_sub, map_add, h.rules.1.com.1 s t, Matrix.add_apply, ← (H i s).2.1 t]; ring) hv dv s₀ t₀
  exact LevelRing.N.eq_zero_of_mul_natCast_eq_zero (K := ℚ_[q]) two_ne_zero (by rw [← this, Matrix.add_apply]; push_cast; ring)

theorem mulRow_of (hE : ExpRow) (hA : AddRow) (hU : UniRow) (hX : ExRow) : MulRow := by
  intro q n n' g _ κ _ Y _ h _ F T' hF ⟨hs, t', ht'⟩
  obtain ⟨T, t, hN⟩ := hX q n n g κ Y Y h h F hF
  obtain rfl : T = T' := hU q n n g κ Y Y h h κ id _ F F T T' t t' ⟨h.rules.1.coc.1, fun i => (h.sat.2 {i} ⟨i, rfl⟩).2.1, fun _ a => a⟩ hs hs
    (fun a => (hs a).2.2 a) hN.1 ht'
  obtain ⟨E, -, J, hG⟩ := gluRow_of hE hA q n n g κ Y Y h h F T t hF hN
  obtain ⟨-, u1, uu⟩ := h.rules.1.coc
  have cw : ∀ i j k, E (Y.X.u i j) * Y.X.u j i ^ q * (E (Y.X.u j k) * Y.X.u k j ^ q) = E (Y.X.u i k) * Y.X.u k i ^ q := fun i j k => by
    rw [← uu i j k, ← uu k j i, map_mul, mul_pow]; ring
  obtain ⟨v, hv⟩ := logRow_of q n n g κ Y Y h h _ (fun i => (hG i).2) cw
  let β : κ → Fin (g + g) → Y.A := fun i => Fin.addCases (Y.X.ph i) 0
  have bz : ∀ i k, β i (zi k) = Y.X.ph i k := fun i k => Fin.addCases_left k
  have bw : ∀ i k, β i (wi k) = 0 := fun i k => Fin.addCases_right k
  clear_value β
  have du : ∀ i j s, Y.X.d s (Y.X.u i j) = Y.X.u i j * (β j s - β i s) := fun i j s =>
    Fin.addCases (fun k => by rw [bz, bz, (h.rules.1.du i j k).2.1]) (fun k => by rw [bw, bw, (h.rules.1.du i j k).1]; simp) s
  have dβ : ∀ i s t, Y.X.d s (β i t) - Y.X.d t (β i s) = (StandardAlternatingMatrix₂ ℤ g s t : ℤ) ∧ StandardAlternatingMatrix₂ Y.A g s t = (StandardAlternatingMatrix₂ ℤ g s t : ℤ) := fun i s t => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) s <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) t <;>
      simp only [bz, bw, (h.rules.1.dph i _ _).1, (h.rules.1.dph i k l).2.1, StandardAlternatingMatrix₂, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd] <;> by_cases e : k = l <;> simp [e, eq_comm, Matrix.one_apply]
  obtain ⟨o⟩ := h.rules.1.coc.1
  have dT : ∀ s a b, Y.X.d s (T a b) = 0 := fun s a b => h.rules.1.base.1 s _ (hN.1.1 a b)
  have dq : ∀ s x, Y.X.d s (q * x) = q * Y.X.d s x := fun s x => by simpa only [pow_one] using d_q (Y.X.d s) 1 x
  refine (sub_eq_zero.1 (cupRow_of q n n g κ Y Y h h _ (fun i s => q * β i s - ∑ a, E (β i a) * T a s) v (fun s t => ?_) fun i s => ⟨?_, fun t => ?_, fun j => ⟨(hv i j).1, ?_⟩⟩)).symm
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, (dβ o _ _).2]
    exact sub_mem (nsmul_mem (intCast_mem _ _) _) (sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (hN.1.1 _ _) (intCast_mem _ _)) (hN.1.1 _ _))
  · refine (characterization_by_components h (Set.mem_singleton i)).2 (sub_mem (mul_mem (natCast_mem _ _) ?_) (sum_mem fun a _ => mul_mem ?_ (toQ (C.chartRing_le_stableSubring h _ (baseRing_le_chartRing₃ h _ (hN.1.1 _ _))))))
    · exact Fin.addCases (fun k => (bz i k).symm ▸ phQ h (Set.mem_singleton i) k) (fun k => (bw i k).symm ▸ zero_mem _) s
    · exact Fin.addCases (fun k => (bz i k).symm ▸ (characterization_by_components h (Set.mem_singleton i)).1 ((hG i).1 k)) (fun k => by rw [bw, map_zero]; exact zero_mem _) a
  · have e : ∀ a b, ((StandardAlternatingMatrix₂ ℤ g a b : ℤ) : Y.A) = E (Y.X.d a (β i b)) - E (Y.X.d b (β i a)) := fun a b => by rw [← map_sub, (dβ i a b).1, map_intCast]
    rw [map_sub, map_sub, dq, dq, sub_sub_sub_comm, ← mul_sub, (dβ i s t).1]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, (dβ o _ _).2, map_sum, Derivation.leibniz, dT, J _ _, smul_eq_mul, mul_zero, zero_add]
    rw [nsmul_eq_mul]
    congr 1
    simp only [e, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have c := cw j i j
    rw [u1, map_one, one_pow, one_mul] at c
    rw [← one_mul (Y.X.d s _), ← c, mul_assoc, (hv i j).2, ← one_mul (_ - _), ← c, mul_assoc]
    congr 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : q.Prime).ne_zero
    have pw : Y.X.u j i ^ q = Y.X.u j i ^ (q - 1) * Y.X.u j i := (pow_sub_one_mul (Fact.out : q.Prime).ne_zero _).symm
    rw [Derivation.leibniz, Derivation.leibniz_pow, J]
    simp only [du, map_mul, map_sub, smul_eq_mul, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    rw [pw]; ring

end MumfordTateTateForms.LG.LevelRing
