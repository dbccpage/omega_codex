import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} {x y z x' y' : F}
def fnC (v : AbsoluteValue F ℝ) (x y : F) : Prop := v x ≤ 1 ∧ v y ≤ 1 ∧ v (x - y) < 1
theorem fnC.rf (h : v x ≤ 1) : fnC v x x := ⟨h, h, by simp⟩
theorem fnC.sy (h : fnC v x y) : fnC v y x := ⟨h.2.1, h.1, by rw [v.map_sub]; exact h.2.2⟩
theorem fn_l1 {n : ℕ} (n0 : n ≠ 0) (h : v (x ^ n) ≤ 1) : v x ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) n0).1 (by rwa [← map_pow])
variable (na : IsNonarchimedean v)
include na
theorem fnC.of (h : v y ≤ 1) (k : v (x - y) < 1) : fnC v x y := ⟨absoluteValue_le_of_sub_le na k.le h, h, k⟩
theorem fnC.tr (h : fnC v x y) (k : fnC v y z) : fnC v x z := ⟨h.1, k.2.1, by simpa using g2_ad na h.2.2 k.2.2⟩
theorem fnC.add (h : fnC v x y) (k : fnC v x' y') : fnC v (x + x') (y + y') :=
  ⟨(na _ _).trans (max_le h.1 k.1), (na _ _).trans (max_le h.2.1 k.2.1), by rw [add_sub_add_comm]; exact g2_ad na h.2.2 k.2.2⟩
theorem fnC.mul (h : fnC v x y) (k : fnC v x' y') : fnC v (x * x') (y * y') :=
  ⟨by rw [map_mul]; exact mul_le_one₀ h.1 (v.nonneg _) k.1, by rw [map_mul]; exact mul_le_one₀ h.2.1 (v.nonneg _) k.2.1, by
    rw [show x * x' - y * y' = x * (x' - y') + y' * (x - y) by ring]; exact g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one h.1 k.2.2) (abv_mul_lt_one_of_le_one_of_lt_one k.2.1 h.2.2)⟩
theorem fnC.pow (h : fnC v x y) (n : ℕ) : fnC v (x ^ n) (y ^ n) := ⟨g2_p1 h.1 n, g2_p1 h.2.1 n, abv_pow_sub_pow_lt_one na h.1 h.2.1 h.2.2 n⟩
theorem fnC.sum {ι : Type} (s : Finset ι) {f g : ι → F} (h : ∀ i ∈ s, fnC v (f i) (g i)) : fnC v (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨s0_sum na s f zero_le_one fun i m => (h i m).1, s0_sum na s g zero_le_one fun i m => (h i m).2.1, by
    rw [← Finset.sum_sub_distrib]; exact valuation_sum_lt na s _ one_pos fun i m => (h i m).2.2⟩
theorem fnC.prod {ι : Type} (s : Finset ι) {f g : ι → F} (h : ∀ i ∈ s, fnC v (f i) (g i)) : fnC v (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fnC.rf (v := v) (x := 1) (by simp)
  | insert a s m i =>
    rw [Finset.prod_insert m, Finset.prod_insert m]
    exact (h a (Finset.mem_insert_self _ _)).mul na (i fun j o => h j (Finset.mem_insert_of_mem o))
variable {p : ℕ} [hp : Fact p.Prime] (vp : v p < 1)
include vp
theorem fn_ad (h : v x ≤ 1) (k : v y ≤ 1) (n : ℕ) : fnC v ((x + y) ^ p ^ n) (x ^ p ^ n + y ^ p ^ n) := by
  induction n with
  | zero => simpa using fnC.rf ((na x y).trans (max_le h k))
  | succ n i =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul]
    refine (i.pow na p).tr na (fnC.of na ((na _ _).trans (max_le (g2_p1 (g2_p1 h _) _) (g2_p1 (g2_p1 k _) _))) ?_)
    rw [← sub_sub]
    exact (s0_add_pow na _ _ (r := 1) (by rw [← map_pow]; exact g2_p1 (g2_p1 h _) _) (by rw [← map_pow]; exact g2_p1 (g2_p1 k _) _)).trans_lt (by simpa using vp)
theorem fn_fs {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, v (f i) ≤ 1) (n : ℕ) : fnC v ((∑ i ∈ s, f i) ^ p ^ n) (∑ i ∈ s, f i ^ p ^ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hp.out.ne_zero] using fnC.rf (v := v) (x := 0) (by simp)
  | insert a s m i =>
    rw [Finset.sum_insert m, Finset.sum_insert m]
    exact (fn_ad na vp (h a (Finset.mem_insert_self _ _)) (s0_sum na s f zero_le_one fun j o => h j (Finset.mem_insert_of_mem o)) n).tr na
      ((fnC.rf (g2_p1 (h a (Finset.mem_insert_self _ _)) _)).add na (i fun j o => h j (Finset.mem_insert_of_mem o)))
theorem fn_nat (m n : ℕ) : fnC v ((m : F) ^ p ^ n) m := by
  induction m with
  | zero => simpa [hp.out.ne_zero] using fnC.rf (v := v) (x := 0) (by simp)
  | succ m i => rw [Nat.cast_succ]; exact (fn_ad na vp i.2.1 (by simp) n).tr na (i.add na (by simpa using fnC.rf (v := v) (x := 1) (by simp)))
theorem fn_inj (n : ℕ) (h : v x ≤ 1) (k : v y ≤ 1) (c : fnC v (x ^ p ^ n) (y ^ p ^ n)) : fnC v x y := by
  have a := fn_ad na vp (x := x - y) ((s0_sub na x y).trans (max_le h k)) k n
  rw [sub_add_cancel] at a
  have := abv_sub_lt_one_of_lt_one na c.2.2 a.2.2
  rw [show x ^ p ^ n - y ^ p ^ n - (x ^ p ^ n - ((x - y) ^ p ^ n + y ^ p ^ n)) = (x - y) ^ p ^ n by ring, map_pow] at this
  exact ⟨h, k, (pow_lt_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 this⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {s s' a a' : F}
  (p2 : p ≠ 2) (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (vp : v p < 1)
include na vp in
theorem abv_derivation_sub_expansion_lt_one (sm : IsSmoothWithCoordinate v D L s) (ha : a ∈ L) (β : Fin p → L) (β1 : ∀ i, v (β i) ≤ 1) (h : v (a - ∑ i, s ^ i.1 * (β i).1 ^ p) < 1) :
    v (D a / D s - ∑ i : Fin p, (i.1 : F) * s ^ (i.1 - 1) * (β i).1 ^ p) < 1 := by
  have d0 := sm.2.2.2.1
  have dv : ∀ b ∈ L, v (D b / D s) ≤ v b := fun b m => by rw [map_div₀]; exact div_le_of_le_mul₀ (v.nonneg _) (v.nonneg _) (sm.2.2.2.2 b m).2
  have e : D a / D s - ∑ i : Fin p, (i.1 : F) * s ^ (i.1 - 1) * (β i).1 ^ p = D (a - ∑ i, s ^ i.1 * (β i).1 ^ p) / D s + ∑ i, s ^ i.1 * ((β i).1 ^ (p - 1) * (D (β i).1 / D s)) * p := by
    rw [map_sub, sub_div, map_sum, Finset.sum_div, sub_add, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.leibniz, D.leibniz_pow, D.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  refine g2_ad na ((dv _ (sub_mem ha (sum_mem fun i _ => mul_mem (pow_mem sm.1.1 _) (pow_mem (β i).2 _)))).trans_lt h) (valuation_sum_lt na _ _ one_pos fun i _ => abv_mul_lt_one_of_le_one_of_lt_one ?_ vp)
  rw [map_mul, map_mul]
  exact mul_le_one₀ (g2_p1 sm.1.2.1 _) (mul_nonneg (v.nonneg _) (v.nonneg _)) (mul_le_one₀ (g2_p1 (β1 i) _) (v.nonneg _) ((dv _ (β i).2).trans (β1 i)))
include p2 na cv
theorem fn_ex (sm : IsSmoothWithCoordinate v D L s) (ha : a ∈ L) (a1 : v a ≤ 1) : ∃ β : Fin p → L, (∀ i, v (β i) ≤ 1) ∧ fnC v a (∑ i, s ^ i.1 * (β i).1 ^ p) := by
  obtain ⟨N, ϖ, le, mem, -, h⟩ := sm.2.1 {⟨a, ha⟩}
  obtain ⟨b, hb⟩ := (h a (mem _ (Finset.mem_singleton_self _))).2 a1
  have c : fnC v (∑ i, s ^ i.1 * ((⟨(b i).1, le (b i).2⟩ : L) : F) ^ p) a := fnC.of na a1 (by rw [v.map_sub]; exact hb)
  exact ⟨fun i => ⟨(b i).1, le (b i).2⟩, fun j => (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 (((s0_holds p F v D L p2 na cv s sm).1 _ j).trans c.1), c.sy⟩
include vp
omit p2 cv in
theorem fn_sq {n : ℕ} (h : fnC v (s' ^ p ^ n) s) {γ β : Fin p → F} (c : ∀ j, fnC v (γ j ^ p ^ n) (β j)) (m e : Fin p → ℕ) :
    fnC v ((∑ j, (m j : F) * s' ^ e j * γ j) ^ p ^ n) (∑ j, (m j : F) * s ^ e j * β j) := by
  have q0 : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  refine (fn_fs na vp _ _ (fun j _ => ?_) n).tr na (fnC.sum na _ fun j _ => ?_)
  · rw [map_mul, map_mul]
    exact mul_le_one₀ (mul_le_one₀ (fn_nat na vp (m j) 0).2.1 (v.nonneg _) (g2_p1 (fn_l1 q0 h.1) _)) (v.nonneg _) (fn_l1 q0 (c j).1)
  · rw [mul_pow, mul_pow, ← pow_mul, mul_comm (e j), pow_mul]
    exact ((fn_nat na vp _ n).mul na (h.pow na _)).mul na (c j)
theorem exists_pow_prime_pow_congr_residue (le : L ≤ L') (sm : IsSmoothWithCoordinate v D L s) (n : ℕ) : ∀ t ∈ L', v (t ^ p ^ n - s) < 1 → ∀ b ∈ L, v b ≤ 1 → ∃ b' ∈ L', fnC v (b' ^ p ^ n) b := by
  induction n with
  | zero => exact fun t _ _ b hb b1 => ⟨b, le hb, by simpa using fnC.rf b1⟩
  | succ n i =>
    intro t ht h b hb b1
    obtain ⟨β, β1, c⟩ := fn_ex p2 na cv sm hb b1
    choose γ γm γc using fun j => i (t ^ p) (pow_mem ht p) (by rwa [← pow_mul, ← pow_succ']) (β j) (β j).2 (β1 j)
    refine ⟨∑ j : Fin p, t ^ j.1 * γ j, sum_mem fun j _ => mul_mem (pow_mem ht _) (γm j), ?_⟩
    have := fn_sq na vp (fnC.of na sm.1.2.1 h) (γ := γ) (β := fun j => (β j).1 ^ p) (fun j => by rw [pow_succ, pow_mul]; exact (γc j).pow na p) (fun _ => 1) fun j => j.1
    simp only [Nat.cast_one, one_mul] at this
    exact this.tr na c.sy
theorem fn_df (le : L ≤ L') (sm : IsSmoothWithCoordinate v D L s) (sm' : IsSmoothWithCoordinate v D L' s') (n : ℕ) (h : v (s' ^ p ^ n - s) < 1) (ha : a ∈ L) (ha' : a' ∈ L') (a1 : v a ≤ 1) (k : v (a' ^ p ^ n - a) < 1) :
    v ((D a' / D s') ^ p ^ n - D a / D s) < 1 := by
  have q0 : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  obtain ⟨β, β1, c⟩ := fn_ex p2 na cv sm ha a1
  choose γ γm γc using fun j => exists_pow_prime_pow_congr_residue p2 na cv vp le sm n s' sm'.1.1 h (β j) (β j).2 (β1 j)
  have sq := fn_sq na vp (fnC.of na sm.1.2.1 h) (γ := fun j => γ j ^ p) (β := fun j => (β j).1 ^ p) (fun j => by rw [← pow_mul, mul_comm, pow_mul]; exact (γc j).pow na p)
  have s1 := sq (fun _ => 1) fun j => j.1
  simp only [Nat.cast_one, one_mul] at s1
  have k' := fnC.of na a1 k
  have e := fn_inj na vp n (fn_l1 q0 k'.1) (fn_l1 q0 s1.1) ((k'.tr na c).tr na s1.sy)
  have d' := abv_derivation_sub_expansion_lt_one na vp sm' ha' (fun j => ⟨γ j, γm j⟩) (fun j => fn_l1 q0 (γc j).1) e.2.2
  have d := abv_derivation_sub_expansion_lt_one na vp sm ha β β1 c.2.2
  have s2 := sq (fun j => j.1) fun j => j.1 - 1
  exact ((((fnC.of na (fn_l1 q0 s2.1) d').pow na _).tr na s2).tr na (fnC.of na s2.2.1 d).sy).2.2
end
end ProPGrothendieck.CurveTowers.W
