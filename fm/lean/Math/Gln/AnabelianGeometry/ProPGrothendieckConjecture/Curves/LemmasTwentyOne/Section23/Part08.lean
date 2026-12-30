import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open ProPGrothendieck.CurveTowers.U.V Finset IsUltrametricDist
section
variable {K : Type} [Field K] (b u w ξ η : K)
def spX : K := ph u w ξ η ^ 2 - u - (ξ + b)
def cubicAuxiliaryElement : K := -w - ph u w ξ η * (spX b u w ξ η - u)
variable {b u w ξ η} {c : K}
theorem addition_formula_scaling (A : K) (A0 : A ≠ 0) (n : u ≠ ξ) : spX (b / A ^ 2) (u / A ^ 2) (w / A ^ 3) (ξ / A ^ 2) (η / A ^ 3) = spX b u w ξ η / A ^ 2 ∧
    cubicAuxiliaryElement (b / A ^ 2) (u / A ^ 2) (w / A ^ 3) (ξ / A ^ 2) (η / A ^ 3) = cubicAuxiliaryElement b u w ξ η / A ^ 3 := by
  have := sub_ne_zero.2 n
  have e : ph (u / A ^ 2) (w / A ^ 3) (ξ / A ^ 2) (η / A ^ 3) = ph u w ξ η / A := by rw [ph, ph, ← add_div, ← sub_div]; field_simp
  simp only [cubicAuxiliaryElement, spX, e]
  constructor <;> field_simp
theorem addX_mul_addX_neg (n : u ≠ ξ) (hw : w ^ 2 = u ^ 3 + b * u ^ 2 + c * u) (hη : η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ) : spX b u w ξ η * spX b u w ξ (-η) = ((u * ξ - c) / (u - ξ)) ^ 2 := by
  have o := sub_ne_zero.2 n
  have k : ∀ η, η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ → spX b u w ξ η * (u - ξ) ^ 2 = u * ξ * (u + ξ) + 2 * b * u * ξ + c * (u + ξ) + 2 * w * η := fun η h => by
    have e : ph u w ξ η * (u - ξ) = w + η := div_mul_cancel₀ _ o
    rw [spX]
    linear_combination (ph u w ξ η * (u - ξ) + (w + η)) * e + hw + h
  rw [div_pow, eq_div_iff (pow_ne_zero 2 o)]
  refine mul_left_cancel₀ (pow_ne_zero 2 o) ?_
  linear_combination (u * ξ * (u + ξ) + 2 * b * u * ξ + c * (u + ξ) - 2 * w * η) * k η hη + spX b u w ξ η * (u - ξ) ^ 2 * k (-η) (by rwa [neg_sq]) - 4 * η ^ 2 * hw - 4 * (u ^ 3 + b * u ^ 2 + c * u) * hη
end
variable {K : Type} [NormedField K] [IsUltrametricDist K] {b c u w ξ η : K} {β τ : ℝ}
theorem norm_sub_le_of_both_le {x y : K} {r : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))
theorem sp_eq {x y : K} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'), norm_neg, max_eq_left h.le]
theorem norm_eq_one_of_norm_sub_one_lt₇ {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by simpa using sp_eq (x := (1 : K)) (y := 1 - x) (by rwa [norm_sub_rev, norm_one])
theorem norm_prod_sub_pow_card_le {I : Finset ℕ} {X : ℕ → K} {B e : ℝ} (B1 : 1 ≤ B) (e0 : 0 ≤ e) (e1 : e ≤ B) (hu : ‖u‖ ≤ B) (h : ∀ i ∈ I, ‖X i - u‖ ≤ e) : ‖∏ i ∈ I, X i - u ^ I.card‖ ≤ B ^ I.card * e := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa
  | insert i I o ih =>
    have a := h i (mem_insert_self _ _)
    have x : ‖X i‖ ≤ B := by simpa using norm_sub_le_of_both_le (a.trans e1) (y := -u) (by rwa [norm_neg])
    rw [prod_insert o, card_insert_of_notMem o, show X i * ∏ i ∈ I, X i - u ^ (I.card + 1) = X i * (∏ i ∈ I, X i - u ^ I.card) - (u - X i) * u ^ I.card by ring]
    refine norm_sub_le_of_both_le ?_ ?_ <;> rw [norm_mul]
    · rw [pow_succ', mul_assoc]
      exact mul_le_mul x (ih fun j m => h j (mem_insert_of_mem m)) (norm_nonneg _) (by positivity)
    · rw [norm_sub_rev, mul_comm, norm_pow]
      exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hu _).trans (pow_le_pow_right₀ B1 (Nat.le_succ _))) a (norm_nonneg _) (by positivity)
section
variable (β1 : 1 ≤ β) (βτ : β < τ) (hb : ‖b‖ ≤ β) (hc : ‖c‖ ≤ β ^ 2)
include β1 βτ hb hc
theorem norm_addition_formula_sub_le (hu : ‖u‖ ≤ β) (hw : ‖w‖ ≤ β ^ 2) (nξ : ‖ξ‖ = τ ^ 2) (nη : ‖η‖ = τ ^ 3) (hη : η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ) :
    ‖spX b u w ξ η - u‖ ≤ β ^ 6 / τ ∧ ‖cubicAuxiliaryElement b u w ξ η - w‖ ≤ β ^ 6 / τ := by
  have τ1 := β1.trans_lt βτ
  have τ0 := one_pos.trans τ1
  have S : ∀ (j : ℕ) (L : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)), (∀ t ∈ L, t.2.1 + t.2.2.1 + 2 * t.2.2.2.1 + 2 * t.2.2.2.2.1 ≤ 6 ∧ 2 * t.2.2.2.2.2.1 + 3 * t.2.2.2.2.2.2 ≤ j) →
      ‖(L.map fun t => t.1 * (u ^ t.2.1 * b ^ t.2.2.1 * c ^ t.2.2.2.1 * w ^ t.2.2.2.2.1 * (ξ ^ t.2.2.2.2.2.1 * η ^ t.2.2.2.2.2.2))).sum‖ ≤ β ^ 6 * τ ^ j := fun j L h => by
    induction L with
    | nil => simp; positivity
    | cons t L ih =>
      rw [List.map_cons, List.sum_cons]
      refine (norm_add_le_max _ _).trans (max_le ?_ (ih fun s m => h s (List.mem_cons_of_mem _ m)))
      obtain ⟨h1, h2⟩ := h t List.mem_cons_self
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one _ _)).trans (le_trans ?_ (mul_le_mul (pow_le_pow_right₀ β1 h1) (pow_le_pow_right₀ τ1.le h2) (by positivity) (by positivity)))
      simp only [norm_mul, norm_pow, nξ, nη, pow_add, pow_mul]
      gcongr
  have q : ‖u - ξ‖ = τ ^ 2 := by rw [norm_sub_rev, sp_eq (by rw [nξ]; nlinarith), nξ]
  have e : ph u w ξ η * (u - ξ) = w + η := div_mul_cancel₀ _ (norm_pos_iff.1 (by rw [q]; positivity))
  have a1 := S 3 [(2, 0, 0, 0, 1, 0, 1), (1, 0, 0, 0, 2, 0, 0), (1, 0, 0, 1, 0, 1, 0), (3, 2, 0, 0, 0, 1, 0), (2, 1, 1, 0, 0, 1, 0), (-2, 3, 0, 0, 0, 0, 0), (-1, 2, 1, 0, 0, 0, 0)] (by decide)
  have a2 := S 5 [(2, 3, 0, 0, 1, 0, 0), (-6, 2, 0, 0, 1, 1, 0), (6, 1, 0, 0, 1, 2, 0), (2, 0, 1, 0, 1, 2, 0), (2, 0, 0, 1, 1, 1, 0), (2, 0, 0, 0, 2, 0, 1), (1, 0, 0, 0, 3, 0, 0), (1, 0, 0, 1, 1, 1, 0), (3, 2, 0, 0, 1, 1, 0), (2, 1, 1, 0, 1, 1, 0), (-2, 3, 0, 0, 1, 0, 0), (-1, 2, 1, 0, 1, 0, 0), (1, 0, 0, 0, 2, 0, 1), (1, 0, 0, 1, 0, 1, 1), (3, 2, 0, 0, 0, 1, 1), (2, 1, 1, 0, 0, 1, 1), (-2, 3, 0, 0, 0, 0, 1), (-1, 2, 1, 0, 0, 0, 1)] (by decide)
  have e1 : (spX b u w ξ η - u) * (u - ξ) ^ 2 = 2 * w * η + w ^ 2 + c * ξ + 3 * u ^ 2 * ξ + 2 * u * b * ξ - 2 * u ^ 3 - u ^ 2 * b := by
    rw [spX]
    linear_combination (ph u w ξ η * (u - ξ) + (w + η)) * e + hη
  replace a1 : ‖(spX b u w ξ η - u) * (u - ξ) ^ 2‖ ≤ β ^ 6 * τ ^ 3 := by
    convert a1 using 2
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    push_cast
    linear_combination e1
  replace a2 : ‖(w - cubicAuxiliaryElement b u w ξ η) * (u - ξ) ^ 3‖ ≤ β ^ 6 * τ ^ 5 := by
    convert a2 using 2
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, cubicAuxiliaryElement]
    push_cast
    linear_combination (spX b u w ξ η - u) * (u - ξ) ^ 2 * e + (w + η) * e1 + 2 * w * hη
  rw [norm_mul, norm_pow, q] at a1 a2
  rw [le_div_iff₀ τ0, le_div_iff₀ τ0, norm_sub_rev _ w]
  exact ⟨le_of_mul_le_mul_right (a1.trans_eq' (by ring)) (by positivity), le_of_mul_le_mul_right (a2.trans_eq' (by ring)) (by positivity)⟩
variable {I : Finset ℕ} {x y : ℕ → K} (H : ∀ i ∈ I, ‖x i‖ = τ ^ 2 ∧ ‖y i‖ = τ ^ 3 ∧ y i ^ 2 = x i ^ 3 + b * x i ^ 2 + c * x i)
include H
omit hb in
theorem norm_bounds_of_prod_on_cubic {m : K} (n : ∀ i ∈ I, u ≠ x i) (hw : w ^ 2 = u ^ 3 + b * u ^ 2 + c * u) (e : u * ∏ i ∈ I, spX b u w (x i) (y i) = m) (e' : u * ∏ i ∈ I, spX b u w (x i) (-y i) = m) :
    (τ ^ 2 ≤ ‖u‖ → (τ ^ I.card) ^ 2 * ‖u‖ ≤ ‖m‖) ∧ (‖u‖ < τ ^ 2 → ‖u‖ ^ (I.card + 1) = ‖m‖ ∨ ‖u‖ ≤ 1 ∧ ‖m‖ ≤ 1) := by
  have τ1 : 1 < τ ^ 2 := by nlinarith
  have c1 : ‖c‖ ≤ τ ^ 2 := by nlinarith
  have F : ‖m‖ = ‖u‖ * ∏ i ∈ I, ‖u * x i - c‖ / ‖u - x i‖ := by
    have : m ^ 2 = (u * ∏ i ∈ I, (u * x i - c) / (u - x i)) ^ 2 := by
      rw [mul_pow, ← prod_pow, ← prod_congr rfl fun i o => addX_mul_addX_neg (n i o) hw (H i o).2.2, prod_mul_distrib]
      linear_combination -m * e - (u * ∏ i ∈ I, spX b u w (x i) (y i)) * e'
    replace this := congrArg norm this
    rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at this
    simp only [this, norm_mul, norm_prod, norm_div]
  have g : 1 < ‖u‖ → ∀ i ∈ I, ‖u * x i - c‖ = ‖u‖ * τ ^ 2 := fun o i m => by rw [sp_eq (by rw [norm_mul, (H i m).1]; nlinarith), norm_mul, (H i m).1]
  refine ⟨fun o => ?_, fun o => ?_⟩
  · rw [F, mul_comm, pow_right_comm, ← prod_const]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity) fun i m => ?_) (norm_nonneg _)
    rw [g (τ1.trans_le o) i m, le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 (n i m))), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_sub_le_of_both_le le_rfl ((H i m).1.trans_le o)) (by positivity)
  have q : ∀ i ∈ I, ‖u - x i‖ = τ ^ 2 := fun i m => by rw [norm_sub_rev, sp_eq (by rwa [(H i m).1]), (H i m).1]
  refine (lt_or_ge 1 ‖u‖).imp (fun l => ?_) fun l => ⟨l, ?_⟩
  · rw [F, prod_congr rfl fun i m => by rw [g l i m, q i m, mul_div_cancel_right₀ _ (by positivity)], prod_const, pow_succ']
  rw [F]
  refine mul_le_one₀ l (by positivity) (prod_le_one₀ (fun _ _ => by positivity) fun i m => ?_)
  rw [q i m, div_le_one (by positivity)]
  exact norm_sub_le_of_both_le (by rw [norm_mul, (H i m).1]; exact mul_le_of_le_one_left (by positivity) l) c1
end
theorem coordinate_estimates_at_points {ι : Type} (G : ι → Prop) {u' w' u w : ι → K} {o : ι} {g : K} {n : ℕ} {C : ℝ} {I : Finset ℕ} {x y : ℕ → K} (hn : I.card = n) (n0 : n ≠ 0) (β1 : 1 ≤ β) (τ0 : 0 < τ) (hC : C = β ^ (2 * n + 8) / τ) (C1 : C < 1)
    (hb : ‖b‖ ≤ β) (hc : ‖c‖ ≤ β ^ 2) (H : ∀ i ∈ I, ‖x i‖ = τ ^ 2 ∧ ‖y i‖ = τ ^ 3 ∧ y i ^ 2 = x i ^ 3 + b * x i ^ 2 + c * x i) (k1 : ‖(∏ i ∈ I, x i) * g ^ 2 - 1‖ ≤ β / τ) (k2 : ‖(∏ i ∈ I, y i) * g ^ 3 - 1‖ ≤ β / τ)
    (o1 : G o) (o2 : u' o = 0) (o3 : u o = 0) (R : ∀ V, G V → (∀ i ∈ I, u' V ≠ x i) ∧ w' V ^ 2 = u' V ^ 3 + b * u' V ^ 2 + c * u' V ∧ w' V * ∏ i ∈ I, cubicAuxiliaryElement b (u' V) (w' V) (x i) (y i) = (∏ i ∈ I, y i) * g ^ 3 * w V ∧
      ∀ V', G V' → ∀ z, z = y ∨ z = -y → (u' V - u' V') * ∏ i ∈ I, (spX b (u' V) (w' V) (x i) (z i) - u' V') = (∏ i ∈ I, (x i - u' V')) * g ^ 2 * (u V - u V')) (V : ι) (hV : G V) :
    (β < ‖u V‖ → ‖u' V‖ ^ (n + 1) = ‖u V‖ ∨ (τ ^ n) ^ 2 * ‖u' V‖ ≤ ‖u V‖ ∧ (τ ^ n) ^ 2 ≤ ‖u V‖) ∧ (‖u V‖ ≤ β → ‖u' V ^ (n + 1) - u V‖ ≤ C ∧ ‖w' V ^ (n + 1) - w V‖ ≤ C ∧
      ∀ V' δ, G V' → ‖u V'‖ ≤ β → δ = ‖u' V - u' V'‖ → ‖u V - u V'‖ ≤ δ * max δ C ^ n) := by
  subst hn
  have E : ∀ k ≤ 2 * I.card + 8, β ^ k / τ ≤ C := fun k l => hC ▸ div_le_div_of_nonneg_right (pow_le_pow_right₀ β1 l) τ0.le
  have E1 : β / τ < 1 := by simpa using (E 1 (by omega)).trans_lt C1
  have βτ := (div_lt_one τ0).1 E1
  have τ1 : β < τ ^ 2 := by nlinarith
  have τ2 : β < (τ ^ I.card) ^ 2 := τ1.trans_le (pow_le_pow_left₀ τ0.le (le_self_pow₀ (β1.trans βτ.le) n0) 2)
  have κ1 := norm_eq_one_of_norm_sub_one_lt₇ (k1.trans_lt E1)
  have κ2 := norm_eq_one_of_norm_sub_one_lt₇ (k2.trans_lt E1)
  have r0 : ∀ V, G V → ∀ z, z = y ∨ z = -y → u' V * ∏ i ∈ I, spX b (u' V) (w' V) (x i) (z i) = (∏ i ∈ I, x i) * g ^ 2 * u V := fun V h z q => by
    simpa only [o2, o3, sub_zero] using (R V h).2.2.2 o o1 z q
  have N : ∀ V, G V → (τ ^ 2 ≤ ‖u' V‖ → (τ ^ I.card) ^ 2 * ‖u' V‖ ≤ ‖u V‖ ∧ (τ ^ I.card) ^ 2 ≤ ‖u V‖) ∧ (‖u' V‖ < τ ^ 2 → ‖u' V‖ ^ (I.card + 1) = ‖u V‖ ∨ ‖u' V‖ ≤ 1 ∧ ‖u V‖ ≤ 1) := fun V h => by
    have := norm_bounds_of_prod_on_cubic β1 βτ hc H (R V h).1 (R V h).2.1 (r0 V h _ (.inl rfl)) (r0 V h _ (.inr rfl))
    rw [norm_mul, κ1, one_mul] at this
    exact ⟨fun l => ⟨this.1 l, (le_mul_of_one_le_right (by positivity) (β1.trans (τ1.le.trans l))).trans (this.1 l)⟩, this.2⟩
  have B : ∀ V, G V → ‖u V‖ ≤ β → ‖u' V‖ ≤ β := fun V h l => not_lt.1 fun q => (lt_or_ge ‖u' V‖ (τ ^ 2)).elim
    (fun k => ((N V h).2 k).elim (fun e => q.not_ge ((le_self_pow₀ (β1.trans q.le) (Nat.succ_ne_zero _)).trans (e.trans_le l))) fun e => q.not_ge (e.1.trans β1)) fun k => τ2.not_ge (((N V h).1 k).2.trans l)
  refine ⟨fun l => (lt_or_ge ‖u' V‖ (τ ^ 2)).imp (fun k => ((N V hV).2 k).resolve_right fun e => l.not_ge (e.2.trans β1)) (N V hV).1, fun l => ?_⟩
  obtain ⟨-, r2, r3, r4⟩ := R V hV
  have b1 := B V hV l
  have β2 : β ≤ β ^ 2 := le_self_pow₀ β1 two_ne_zero
  have b2 : ‖w' V‖ ≤ β ^ 2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by
    rw [← norm_pow, r2]
    refine le_trans ((norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)) (show β ^ 3 ≤ _ by rw [← pow_mul]; exact pow_le_pow_right₀ β1 (by omega))
    · rw [norm_pow]; gcongr
    · rw [norm_mul, norm_pow, pow_succ' β 2]; gcongr
    · rw [norm_mul, pow_succ β 2]; gcongr)
  have nr := fun i m => norm_addition_formula_sub_le β1 βτ hb hc b1 b2 (H i m).1 (H i m).2.1 (H i m).2.2
  have fr : ∀ (z m κ : K) (X : ℕ → K), ‖z‖ ≤ β ^ 2 → (∀ i ∈ I, ‖X i - z‖ ≤ β ^ 6 / τ) → ‖κ - 1‖ ≤ β / τ → z * ∏ i ∈ I, X i = κ * m → ‖z ^ (I.card + 1) - m‖ ≤ C := fun z m κ X a1 a2 a3 a4 => by
    have a5 : ‖κ * m - z ^ (I.card + 1)‖ ≤ C := by
      rw [← a4, pow_succ', ← mul_sub, norm_mul]
      exact (mul_le_mul a1 (norm_prod_sub_pow_card_le (β1.trans β2) (by positivity) ((E 6 (by omega)).trans (C1.le.trans (β1.trans β2))) a1 a2) (norm_nonneg _) (by positivity)).trans_eq (by rw [hC]; ring)
    have a6 : ‖m‖ ≤ (β ^ 2) ^ (I.card + 1) := by
      have := norm_sub_le_of_both_le (a5.trans (C1.le.trans (one_le_pow₀ (β1.trans β2)))) (y := -z ^ (I.card + 1)) (by rw [norm_neg, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) a1 _)
      rwa [sub_neg_eq_add, sub_add_cancel, norm_mul, norm_eq_one_of_norm_sub_one_lt₇ (a3.trans_lt E1), one_mul] at this
    rw [show z ^ (I.card + 1) - m = (κ - 1) * m - (κ * m - z ^ (I.card + 1)) by ring]
    refine norm_sub_le_of_both_le ?_ a5
    rw [norm_mul]
    exact (mul_le_mul a3 a6 (norm_nonneg _) (by positivity)).trans ((E (2 * I.card + 3) (by omega)).trans_eq' (by ring))
  refine ⟨fr _ _ _ _ (b1.trans β2) (fun i m => (nr i m).1) k1 (r0 V hV _ (.inl rfl)), fr _ _ _ _ b2 (fun i m => (nr i m).2) k2 r3, fun V' δ h' l' e => ?_⟩
  have := congrArg norm (r4 V' h' _ (.inl rfl))
  rw [norm_mul, norm_prod] at κ1
  rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_prod, prod_congr (s₂ := I) (g := fun i => ‖x i‖) rfl fun i m => sp_eq (((B V' h' l').trans_lt τ1).trans_eq (H i m).1.symm), κ1, one_mul, ← e] at this
  rw [← this, ← prod_const]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => ?_) (e ▸ norm_nonneg _)
  rw [← sub_sub_sub_cancel_right _ _ (u' V)]
  exact norm_sub_le_of_both_le (le_max_of_le_right ((nr i m).1.trans (E 6 (by omega)))) (le_max_of_le_left (by rw [norm_sub_rev, e]))
end ProPGrothendieck.CurveTowers.U
