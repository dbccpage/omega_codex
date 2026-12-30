import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies

namespace Grand.Series

open Limit

variable {ι κ E F G : Type*} {H H' w w' : ι → ℝ}

def Rapid [Norm E] (H w : ι → ℝ) (f : ι → E) : Prop := ∃ C : ℕ, ∀ K : ℕ, ∃ M : ℝ, ∀ i, big (w i) ^ K * ‖f i‖ ≤ M * big (H i) ^ C

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] {f f' : ι → E} {g : ι → F} {a : ι → ℝ}

theorem big_pow_pos (r : ℝ) (k : ℕ) : 0 < big r ^ k := pow_pos (big_pos r) k

theorem rapid_iff_le : Rapid H w f ↔ ∃ a b : ι → ℝ, Negligible w a ∧ Bounded H b ∧ ∀ i, ‖f i‖ ≤ ‖a i‖ * ‖b i‖ := by
  constructor
  · rintro ⟨C, h⟩
    refine ⟨fun i => ‖f i‖ / big (H i) ^ C, fun i => big (H i) ^ C, fun K => (h K).imp fun M l i => ?_, Bounded.self.big.pow C, fun i => ?_⟩
    · rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (big_pow_pos _ _).le), ← mul_div_assoc, div_le_iff₀ (big_pow_pos _ _)]
      exact l i
    · rw [← norm_mul, div_mul_cancel₀ _ (big_pow_pos _ _).ne', norm_norm]
  · rintro ⟨a, b, n, ⟨C, c⟩, l⟩
    refine ⟨C, fun K => (n K).imp fun M m i => ?_⟩
    have p := (big_pow_pos (w i) K).le
    calc _ ≤ big (w i) ^ K * ‖a i‖ * ‖b i‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (l i) p
      _ ≤ _ := mul_le_mul (m i) (c i) (norm_nonneg _) ((mul_nonneg p (norm_nonneg _)).trans (m i))

theorem rapid_iff (h : ∀ i, 1 ≤ H i) (o : ∀ i, 1 ≤ w i) : Rapid H w f ↔ ∃ C : ℕ, ∀ K : ℕ, ∃ M : ℝ, ∀ i, w i ^ K * ‖f i‖ ≤ M * H i ^ C := by
  refine exists_congr fun C => forall_congr' fun K => ⟨fun ⟨M, l⟩ => ⟨|M| * 2 ^ C, fun i => ?_⟩, fun ⟨M, l⟩ => ⟨2 ^ K * |M|, fun i => ?_⟩⟩
  all_goals have := zero_le_one.trans (o i); have := zero_le_one.trans (h i); have := (big_pos (H i)).le; have := (big_pos (w i)).le
  · calc _ ≤ big (w i) ^ K * ‖f i‖ := by gcongr; exact le_big _
      _ ≤ |M| * (2 * H i) ^ C := (l i).trans (by gcongr; exacts [le_abs_self M, big_le (h i)])
      _ = _ := by ring
  · calc _ ≤ (2 * w i) ^ K * ‖f i‖ := by gcongr; exact big_le (o i)
      _ = 2 ^ K * (w i ^ K * ‖f i‖) := by ring
      _ ≤ 2 ^ K * (|M| * big (H i) ^ C) := mul_le_mul_of_nonneg_left ((l i).trans (by gcongr; exacts [le_abs_self M, le_big _])) (by positivity)
      _ = _ := by ring

namespace Rapid

theorem mono (r : Rapid H w g) (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : Rapid H w f :=
  r.imp fun _ c K => (c K).imp fun _ l i => (mul_le_mul_of_nonneg_left (h i) (big_pow_pos _ _).le).trans (l i)

theorem of_le (r : Rapid H w a) (h : ∀ i, ‖f i‖ ≤ a i) : Rapid H w f := r.mono fun i => (h i).trans (le_abs_self _)
theorem congr (r : Rapid H w f) (h : ∀ i, f i = f' i) : Rapid H w f' := r.mono fun i => by rw [h]
theorem norm (r : Rapid H w f) : Rapid H w fun i => ‖f i‖ := r.mono fun _ => (norm_norm _).le
theorem neg (r : Rapid H w f) : Rapid H w fun i => -f i := r.mono fun _ => (norm_neg _).le

theorem comp (r : Rapid H w f) (e : κ → ι) : Rapid (fun k => H (e k)) (fun k => w (e k)) fun k => f (e k) :=
  r.imp fun _ c K => (c K).imp fun _ l k => l (e k)

theorem of_negligible (n : Negligible w f) : Rapid H w f := rapid_iff_le.2 ⟨_, _, n.norm, .const (1 : ℝ), by simp⟩
theorem zero : Rapid H w fun _ => (0 : E) := of_negligible .zero

theorem bounded (r : Rapid H w f) : Bounded H f := by
  obtain ⟨C, h⟩ := r
  obtain ⟨M, l⟩ := h 0
  exact .of_le_mul_big M C (by simpa using l)

theorem trans (r : Rapid H w f) (h : Bounded H' H) (l : Bounded w w') : Rapid H' w' f :=
  let ⟨a, b, n, c, m⟩ := rapid_iff_le.1 r
  rapid_iff_le.2 ⟨a, b, n.trans l, c.trans h, m⟩

theorem negligible (r : Rapid H w f) (h : Bounded w H) : Negligible w f :=
  let ⟨_, _, n, c, m⟩ := rapid_iff_le.1 r
  n.of_le_mul (c.trans h) m

theorem of_le_mul {x : ι → G} (r : Rapid H w f) (b : Bounded H g) (h : ∀ i, ‖x i‖ ≤ ‖f i‖ * ‖g i‖) : Rapid H w x := by
  obtain ⟨a, c, n, d, m⟩ := rapid_iff_le.1 r
  refine rapid_iff_le.2 ⟨a, _, n, d.mul b.norm, fun i => (h i).trans ?_⟩
  rw [norm_mul, norm_norm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (m i) (norm_nonneg _)

theorem add (r : Rapid H w f) (r' : Rapid H w f') : Rapid H w fun i => f i + f' i := by
  obtain ⟨a, c, n, d, m⟩ := rapid_iff_le.1 r
  obtain ⟨a', c', n', d', m'⟩ := rapid_iff_le.1 r'
  refine rapid_iff_le.2 ⟨_, _, n.norm.add n'.norm, d.norm.add d'.norm, fun i => (norm_add_le_of_le (m i) (m' i)).trans ?_⟩
  rw [Real.norm_of_nonneg (r := _ + _) (by positivity), Real.norm_of_nonneg (r := _ + _) (by positivity)]
  nlinarith [mul_nonneg (norm_nonneg (a i)) (norm_nonneg (c' i)), mul_nonneg (norm_nonneg (a' i)) (norm_nonneg (c i))]

theorem sub (r : Rapid H w f) (r' : Rapid H w f') : Rapid H w fun i => f i - f' i := (r.add r'.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem sum {s : Finset κ} {f : κ → ι → E} (h : ∀ k ∈ s, Rapid H w (f k)) : Rapid H w fun i => ∑ k ∈ s, f k i :=
  (Finset.sum_induction f (Rapid H w) (fun _ _ => add) zero h).congr (by simp)

theorem of_exists [Finite κ] {g : κ → ι → F} (r : ∀ k, Rapid H w (g k)) (h : ∀ i, ∃ k, ‖f i‖ ≤ ‖g k i‖) : Rapid H w f :=
  have := Fintype.ofFinite κ
  (sum (s := .univ) fun k _ => (r k).norm).of_le fun i => (h i).elim fun k l =>
    l.trans (Finset.single_le_sum (f := fun k => ‖g k i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k))

theorem cover [Finite κ] (p : κ → ι → Prop) (c : ∀ i, ∃ k, p k i) (h : ∀ k, Rapid (fun i : {i // p k i} => H i) (fun i => w i) fun i => f i) :
    Rapid H w f := by
  classical
  refine of_exists (g := fun k i => if p k i then f i else 0) (fun k => (h k).imp fun C c K => (c K).elim fun M l => ⟨|M|, fun i => ?_⟩)
    fun i => (c i).imp fun k q => by simp [q]
  have := big_pow_pos (H i) C
  dsimp only
  split_ifs with q
  · exact (l ⟨i, q⟩).trans (by gcongr; exact le_abs_self M)
  · rw [norm_zero, mul_zero]; positivity

theorem by_cases (p : ι → Prop) (h : Rapid (fun i : {i // p i} => H i) (fun i => w i) fun i => f i)
    (h' : Rapid (fun i : {i // ¬p i} => H i) (fun i => w i) fun i => f i) : Rapid H w f :=
  cover (fun (b : Bool) i => bif b then p i else ¬p i) (fun i => by simpa using em' (p i)) fun | true => h | false => h'

theorem rpow (r : Rapid H w f) {s : ℝ} (p : 0 < s) : Rapid H w fun i => ‖f i‖ ^ s := by
  obtain ⟨a, c, n, d, m⟩ := rapid_iff_le.1 r
  refine rapid_iff_le.2 ⟨_, _, n.norm.rpow p, d.norm.rpow p.le, fun i => ?_⟩
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (m i) p.le

theorem of_weight_le (b : Bounded H f) (A : ℝ) (h : ∀ i, big (w i) ≤ A) : Rapid H w f :=
  b.imp fun _ c K => ⟨A ^ K, fun i =>
    mul_le_mul (pow_le_pow_left₀ (big_pos _).le (h i) K) (c i) (norm_nonneg _) (pow_nonneg ((big_pos _).le.trans (h i)) K)⟩

theorem add_weight (r : Rapid H w f) (r' : Rapid H w' f) : Rapid H (fun i => w i + w' i) f := by
  refine by_cases (fun i => |w i| ≤ |w' i|) ((r'.comp _).trans .self ((Bounded.self.abs.add Bounded.self.abs).of_abs_le fun i => ?_))
    ((r.comp _).trans .self ((Bounded.self.abs.add Bounded.self.abs).of_abs_le fun i => ?_))
  · linarith [abs_add_le (w i) (w' i), i.2]
  · linarith [abs_add_le (w i) (w' i), not_le.1 i.2]

theorem of_forall (b : Bounded H f) (h : ∀ C : ℕ, Negligible (fun i : {i // big (H i) ≤ big (w i) ^ C} => w i) fun i => f i) : Rapid H w f := by
  obtain ⟨C, c⟩ := b
  refine ⟨C + 1, fun K => (h K K).elim fun M l => ⟨max M 1, fun i => ?_⟩⟩
  rcases le_total (big (H i)) (big (w i) ^ K) with q | q
  · exact (l ⟨i, q⟩).trans ((le_max_left M 1).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_big _))))
  · refine (mul_le_mul q (c i) (norm_nonneg _) (big_pos _).le).trans ?_
    rw [← pow_succ']
    exact le_mul_of_one_le_left (big_pow_pos _ _).le (le_max_right M 1)

end Rapid

end Grand.Series
