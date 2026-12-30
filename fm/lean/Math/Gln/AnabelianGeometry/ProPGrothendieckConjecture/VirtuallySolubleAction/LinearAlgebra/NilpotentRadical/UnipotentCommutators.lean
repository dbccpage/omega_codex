import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Submodule
section
variable {K B : Type} [Field K] [Ring B] [Algebra K B] {J : Submodule K B}
theorem pow_succ_mul_top_eq (i : ℕ) : J ^ (i + 1) * ⊤ = J * (J ^ i * ⊤) := by rw [_root_.pow_succ', mul_assoc]
theorem pow_succ_mul_top_le (i : ℕ) : J ^ (i + 1) * ⊤ ≤ J ^ i * ⊤ := by rw [_root_.pow_succ, mul_assoc]; exact mul_le_mul' le_rfl le_top
theorem gr_z : J ^ 0 * ⊤ = ⊤ := by rw [_root_.pow_zero, _root_.one_mul]
variable (J) in
def grT (d : ℕ) : Submodule K B := ⨅ (i) (v ∈ J ^ i * ⊤), (J ^ (i + d) * ⊤).comap (LinearMap.mulRight K v)
theorem gr_t {d x} : x ∈ grT J d ↔ ∀ i, ∀ v ∈ J ^ i * ⊤, x * v ∈ J ^ (i + d) * ⊤ := by simp [grT]
theorem gr_1 : J ≤ grT J 1 := fun _ m => gr_t.2 fun i _ n => pow_succ_mul_top_eq (J := J) i ▸ mul_mem_mul m n
theorem gr_10 : grT J 1 ≤ grT J 0 := fun _ m => gr_t.2 fun i v n => pow_succ_mul_top_le i (gr_t.1 m i v n)
theorem gr_m {a b x y} (u : x ∈ grT J a) (w : y ∈ grT J b) : x * y ∈ grT J (b + a) := gr_t.2 fun i v m => by rw [mul_assoc, ← add_assoc]; exact gr_t.1 u _ _ (gr_t.1 w i v m)
theorem gr_p {a x} (u : x ∈ grT J a) (k : ℕ) : x ^ k ∈ grT J (k * a) := by
  induction k with
  | zero => exact gr_t.2 fun i v m => by simpa using m
  | succ k h => rw [_root_.pow_succ', Nat.succ_mul]; exact gr_m u h
theorem gr_l {a x y} (u : x ∈ grT J 0) (w : y ∈ grT J a) : x * y ∈ grT J a := by simpa only [add_zero] using gr_m u w
theorem gr_r {a x y} (u : x ∈ grT J a) (w : y ∈ grT J 0) : x * y ∈ grT J a := by simpa only [zero_add] using gr_m u w
theorem gr_q {x} (u : x ∈ grT J 0) (k : ℕ) : x ^ k ∈ grT J 0 := by simpa only [mul_zero] using gr_p u k
theorem gr_0 {x} (h : ∀ a ∈ J, ∃ b ∈ J, x * a - b * x ∈ J) : x ∈ grT J 0 := gr_t.2 fun i => by
  induction i with
  | zero => exact fun _ _ => gr_z.ge trivial
  | succ i k =>
    rw [add_zero, pow_succ_mul_top_eq]
    refine fun v m => Submodule.mul_induction_on m (fun a s u t => ?_) fun _ _ s t => by rw [mul_add]; exact add_mem s t
    obtain ⟨b, c, d⟩ := h a s
    convert add_mem (mul_mem_mul d t) (mul_mem_mul c (k u t)) using 1
    noncomm_ring
theorem pow_sub_pow_mem_filtration_one {x y} (u : x ∈ grT J 0) (w : y ∈ grT J 0) (h : x - y ∈ grT J 1) (k : ℕ) : x ^ k - y ^ k ∈ grT J 1 := by
  induction k with
  | zero => simp
  | succ k i => convert add_mem (gr_r i u) (gr_l (gr_q w k) h) using 1; rw [_root_.pow_succ, _root_.pow_succ]; noncomm_ring
theorem gr_n {n} (z : J ^ n * ⊤ = ⊥) {x} (h : x ∈ grT J 1) : IsNilpotent x := ⟨n, by
  have := gr_t.1 (gr_p h n) 0 1 (gr_z.ge trivial)
  rwa [zero_add, _root_.mul_one, _root_.mul_one, z] at this⟩
theorem gr_nn {n} (z : J ^ n * ⊤ = ⊥) {x a} (u : x ∈ grT J 0) (w : a ∈ grT J 0) (h : a * x - x * a ∈ grT J 1) (o : IsNilpotent x) : IsNilpotent (x * a) := by
  have c : ∀ k, a * x ^ k - x ^ k * a ∈ grT J 1 := fun k => by
    induction k with
    | zero => simp
    | succ k i => convert add_mem (gr_r i u) (gr_l (gr_q u k) h) using 1; rw [_root_.pow_succ]; noncomm_ring
  have d : ∀ k, (x * a) ^ k - x ^ k * a ^ k ∈ grT J 1 := fun k => by
    induction k with
    | zero => simp
    | succ k i => convert add_mem (gr_l (gr_l u w) i) (gr_r (gr_l u (c k)) (gr_q w k)) using 1; rw [_root_.pow_succ', _root_.pow_succ', _root_.pow_succ']; noncomm_ring
  obtain ⟨k, o⟩ := o
  have := d k
  rw [o, zero_mul, sub_zero] at this
  exact (gr_n z this).of_pow
theorem gr_nil [FiniteDimensional K B] (m : J * J ≤ J) (h : ∀ a ∈ J, IsNilpotent a) : ∃ n, J ^ n * ⊤ = ⊥ := by
  obtain ⟨_, ⟨n, rfl⟩, mn⟩ := wellFounded_lt.has_min (Set.range fun n => J ^ n * ⊤) ⟨_, 0, rfl⟩
  refine ⟨n, by_contra fun o => ?_⟩
  have e := (pow_succ_mul_top_le (J := J) n).eq_of_not_lt (mn _ ⟨n + 1, rfl⟩)
  rw [pow_succ_mul_top_eq] at e
  generalize J ^ n * ⊤ = W at e o
  obtain ⟨U, ⟨l, s⟩, mx⟩ := wellFounded_gt.has_min {U | U < W ∧ J * U ≤ U} ⟨⊥, bot_lt_iff_ne_bot.2 o, by simp⟩
  refine l.not_ge (e.ge.trans (mul_le.2 fun a u w t => ?_))
  have k : U ⊔ J * span K {w} ≤ W := sup_le l.le ((mul_le_mul' le_rfl (by simpa)).trans e.le)
  obtain q | q := k.lt_or_eq
  · exact (le_sup_left.eq_of_not_lt (mx _ ⟨q, by rw [Submodule.mul_sup, ← mul_assoc]; exact sup_le_sup s (mul_le_mul' m le_rfl)⟩)).ge (mem_sup_right (mul_mem_mul u (mem_span_singleton_self w)))
  obtain ⟨y, c, _, d, f⟩ := mem_sup.1 (q.ge t)
  obtain ⟨b, g, rfl⟩ := mem_mul_span_singleton.1 d
  have : ∀ j, w - b ^ j * w ∈ U := fun j => by
    induction j with
    | zero => simp
    | succ j i => convert add_mem c (s (mul_mem_mul g i)) using 1; rw [eq_sub_of_add_eq f, _root_.pow_succ']; noncomm_ring
  obtain ⟨j, r⟩ := h b g
  exact s (mul_mem_mul u (by simpa [r] using this j))
end
variable {K n Γ : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n] [Group Γ]
open Matrix
theorem exists_pow_mul_top_eq_bot_of_trace_eq_zero {J : Submodule K (Matrix n n K)} (m : J * J ≤ J) (h : ∀ a ∈ J, a.trace = 0) : ∃ n, J ^ n * ⊤ = ⊥ := gr_nil m fun a u => by
  rw [← IsNilpotent.map_iff (f := toLinAlgEquiv' (R := K) (n := n)) toLinAlgEquiv'.injective]
  refine isNilpotent_of_trace_pow_succ_eq_zero fun k => ?_
  rw [← map_pow]
  refine (trace_toLin'_eq _).trans (h _ ?_)
  induction k with
  | zero => simpa
  | succ k i => rw [_root_.pow_succ]; exact m (mul_mem_mul i u)
theorem gr_st (ρ : Γ →* Matrix n n K) (h : ∀ g ∈ commutator Γ, IsNilpotent (ρ g - 1)) {A J} (eA : A = span K (Set.range ρ)) (eJ : J = span K {a ∈ A | IsNilpotent a}) :
    A * A ≤ A ∧ (∀ x, x ∈ J ↔ x ∈ A ∧ ∀ a ∈ A, (x * a).trace = 0) ∧ (∃ m, J ^ m * ⊤ = ⊥) ∧ ∀ x, (∀ a ∈ A, x * a - a * x ∈ A) → x ∈ grT J 0 ∧ ∀ a ∈ A, x * a - a * x ∈ J ∧ (IsNilpotent x → (x * a).trace = 0) := by
  have mA : A * A ≤ A := by
    rw [eA, span_mul_span, span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact subset_span ⟨a * b, map_mul ..⟩
  have t0 : ∀ {x : Matrix n n K}, IsNilpotent x → x.trace = 0 := fun o => (isNilpotent_trace_of_isNilpotent o).eq_zero
  obtain ⟨R, r⟩ : ∃ R : Submodule K (Matrix n n K), ∀ x, x ∈ R ↔ x ∈ A ∧ ∀ a ∈ A, (x * a).trace = 0 := ⟨A ⊓ ⨅ b ∈ A, (traceLinearMap n K K ∘ₗ LinearMap.mulRight K b).ker, by simp⟩
  obtain ⟨m, z⟩ := exists_pow_mul_top_eq_bot_of_trace_eq_zero (J := R) (mul_le.2 fun a u b w => (r _).2 ⟨mA (mul_mem_mul ((r a).1 u).1 ((r b).1 w).1), fun c s => by
    rw [mul_assoc]; exact ((r a).1 u).2 _ (mA (mul_mem_mul ((r b).1 w).1 s))⟩) fun a u => by simpa using ((r a).1 u).2 1 (eA ▸ subset_span ⟨1, map_one ρ⟩)
  have br : ∀ x a b : Matrix n n K, ((x * a - a * x) * b).trace = (x * (a * b - b * a)).trace := fun x a b => by
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm a, mul_assoc]
  have cm : ∀ a ∈ A, ∀ b ∈ A, a * b - b * a ∈ R := fun a u b w => by
    let I := span K ((ρ · - 1) '' (commutator Γ : Set Γ))
    have j : ∀ k ∈ commutator Γ, ρ k - 1 ∈ I := fun k m => subset_span ⟨k, m, rfl⟩
    obtain ⟨l, y⟩ := exists_pow_mul_top_eq_bot_of_trace_eq_zero (J := I) (by
      rw [span_mul_span, span_le]
      rintro _ ⟨_, ⟨a, u, rfl⟩, _, ⟨b, w, rfl⟩, rfl⟩
      show (ρ a - 1) * (ρ b - 1) ∈ I
      convert sub_mem (sub_mem (j _ (mul_mem u w)) (j a u)) (j b w) using 1
      rw [map_mul]; noncomm_ring) ((span_le (p := (traceLinearMap n K K).ker)).2 (by rintro _ ⟨a, u, rfl⟩; exact t0 (h a u)))
    have a0 : A ≤ grT I 0 := eA.trans_le (span_le.2 (by
      rintro _ ⟨k, rfl⟩
      have cj : I ≤ I.comap (LinearMap.mulLeft K (ρ k) ∘ₗ LinearMap.mulRight K (ρ k⁻¹)) := span_le.2 (by
        rintro _ ⟨a, u, rfl⟩
        convert j _ (Subgroup.Normal.conj_mem inferInstance a u k) using 1
        simp [mul_sub, sub_mul, ← map_mul, mul_assoc])
      exact gr_0 fun a u => ⟨_, cj u, by simp [mul_assoc, ← map_mul]⟩))
    have : map₂ (LinearMap.mul K _ - (LinearMap.mul K _).flip) A A ≤ grT I 1 := by
      rw [eA, map₂_span_span, span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      convert gr_r (gr_1 (j _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))) (a0 (eA.ge (subset_span ⟨b * a, rfl⟩))) using 1
      simp [sub_mul, ← map_mul, commutatorElement_def, mul_assoc]
    exact (r _).2 ⟨sub_mem (mA (mul_mem_mul u w)) (mA (mul_mem_mul w u)), fun c s => t0 (gr_n y (gr_r (this (apply_mem_map₂ _ u w)) (a0 s)))⟩
  have k0 : ∀ x, (∀ a ∈ A, x * a - a * x ∈ A) → x ∈ grT R 0 := fun x s => gr_0 fun a u => ⟨a, u, (r _).2 ⟨s a ((r a).1 u).1, fun b w => by
    rw [← neg_sub, neg_mul, trace_neg, br, ((r a).1 u).2 _ (s b w), neg_zero]⟩⟩
  have k : ∀ x, (∀ a ∈ A, x * a - a * x ∈ A) → x ∈ grT R 0 ∧ ∀ a ∈ A, x * a - a * x ∈ R ∧ (IsNilpotent x → (x * a).trace = 0) := fun x s => ⟨k0 x s, fun a u =>
    have q := (r _).2 ⟨s a u, fun b w => (br x a b).trans (t0 (gr_n z (gr_l (k0 x s) (gr_1 (cm a u b w)))))⟩
    ⟨q, fun o => t0 (gr_nn z (k0 x s) (k0 a fun b w => ((r _).1 (cm a u b w)).1) (gr_1 (by rw [← neg_sub]; exact neg_mem q)) o)⟩⟩
  obtain rfl : J = R := eJ.trans ((span_le.2 fun x s => (r x).2 ⟨s.1, fun a u => ((k x fun b w => ((r _).1 (cm x s.1 b w)).1).2 a u).2 s.2⟩).antisymm
    fun x s => subset_span ⟨((r x).1 s).1, gr_n z (gr_1 s)⟩)
  exact ⟨mA, r, ⟨m, z⟩, k⟩
end ProPGrothendieck.VirtuallySolubleAction
