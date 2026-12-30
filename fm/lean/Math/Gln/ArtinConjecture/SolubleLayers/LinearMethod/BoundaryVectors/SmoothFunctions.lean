import Mathlib
noncomputable section
namespace ArtinSoluble.L.Vec.Smooth
variable {I R K : Type} [NormedCommRing R] [IsUltrametricDist R] [NormedField K] [IsUltrametricDist K]
  {δ ε c d : ℝ} {n : ℕ} {f g : (I →₀ ℕ) → R} {u : (I →₀ ℕ) → K}

@[elab_as_elim] theorem ind {P : (I →₀ ℕ) → Prop} (m) (zero : P 0) (succ : ∀ m i, P m → P (m + .single i 1)) : P m := by
  refine Finsupp.induction₂ m zero ?_
  rintro i n m - - h
  induction n with
  | zero => simpa
  | succ n ih => simpa [add_assoc] using succ _ i ih

theorem add_le {a b : R} (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ c) : ‖a + b‖ ≤ c := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
theorem norm_unit {a : K} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1) (by simpa using h.ne)

def Bd (δ : ℝ) : ℕ → ℝ → ((I →₀ ℕ) → R) → Prop
  | 0, _, _ => True
  | n + 1, c, f => (∀ k, ‖f k‖ ≤ c) ∧ ∀ i, Bd δ n (c * δ) fun k => f (k + .single i 1) - f k

namespace Bd
theorem congr (h : Bd δ n c f) (a : c = d) (b : ∀ k, f k = g k) : Bd δ n d g := a ▸ funext b ▸ h

theorem pred (h : Bd δ (n + 1) c f) : Bd δ n c f := by
  induction n generalizing c f with
  | zero => trivial
  | succ n ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

theorem shift (h : Bd δ n c f) (m) : Bd δ n c fun k => f (k + m) := by
  induction n generalizing c f with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => h.1 _, fun i => (ih (h.2 i)).congr rfl fun k => by rw [add_right_comm]⟩

theorem const (h0 : 0 ≤ δ) {a : R} (h : ‖a‖ ≤ c) : Bd (I := I) δ n c fun _ => a := by
  induction n generalizing c a with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => h, fun i => ih (a := a - a) (by simpa using mul_nonneg ((norm_nonneg _).trans h) h0)⟩

theorem add (h : Bd δ n c f) (k : Bd δ n c g) : Bd δ n c fun k => f k + g k := by
  induction n generalizing c f g with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => add_le (h.1 _) (k.1 _), fun i => (ih (h.2 i) (k.2 i)).congr rfl fun _ => by ring⟩

theorem sum (h0 : 0 ≤ δ) (c0 : 0 ≤ c) {J : Type} [Fintype J] {f : J → (I →₀ ℕ) → R} (h : ∀ j, Bd δ n c (f j)) : Bd δ n c fun k => ∑ j, f j k :=
  (Finset.univ.sum_induction f (Bd δ n c) (fun _ _ => add) (const h0 (a := 0) (by simpa)) fun j _ => h j).congr rfl (by simp)

theorem mul (h : Bd δ n c f) (k : Bd δ n d g) : Bd δ n (c * d) fun k => f k * g k := by
  induction n generalizing c d f g with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => norm_mul_le_of_le (h.1 _) (k.1 _), fun i => ((ih h.pred (k.2 i)).add
      ((ih (h.2 i) (k.pred.shift (.single i 1))).congr (by ring) fun _ => rfl)).congr (by ring) fun _ => by ring⟩

theorem inv (h : Bd δ n 1 u) (e : ∀ k, ‖u k‖ = 1) : Bd δ n 1 fun k => (u k)⁻¹ := by
  have u0 : ∀ k, u k ≠ 0 := fun k h => by simpa [h] using e k
  induction n with
  | zero => trivial
  | succ n ih =>
    have neg : ∀ {n c} {u : (I →₀ ℕ) → K}, Bd δ n c u → Bd δ n c fun k => -u k := fun {n} => by
      induction n with
      | zero => intros; trivial
      | succ n ih => exact fun h => ⟨by simpa using h.1, fun i => (ih (h.2 i)).congr rfl fun _ => by ring⟩
    exact ⟨by simp [e], fun i => (((neg (h.2 i)).mul (ih h.pred)).mul ((ih h.pred).shift (.single i 1))).congr (by ring)
      fun k => by field_simp [u0]; ring⟩

theorem osc (h : Bd δ 2 c f) (h0 : 0 ≤ c * δ) (k) : ‖f k - f 0‖ ≤ c * δ := by
  induction k using ind with
  | zero => simpa
  | succ k i ih => simpa using add_le ((h.2 i).1 k) ih

theorem mono (h : Bd δ n c f) (h0 : 0 ≤ δ) (l : c ≤ d) : Bd δ n d f := by
  induction n generalizing c d f with
  | zero => trivial
  | succ n ih => exact ⟨fun k => (h.1 k).trans l, fun i => ih (h.2 i) (by gcongr)⟩

theorem of_sub {z : R} (h : Bd δ n c fun k => f k - z) (h0 : 0 ≤ δ) (l : c ≤ 1) (hz : ‖z‖ ≤ 1) : Bd δ n 1 f :=
  ((h.mono h0 l).add (const h0 hz)).congr rfl (by simp)

theorem comp [NormOneClass R] (e0 : 0 ≤ ε) (e1 : ε < 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) {ψ : K → R}
    (mul : ∀ u v : K, ‖u - 1‖ < 1 → ‖v - 1‖ < 1 → ψ (u * v) = ψ u * ψ v)
    (hψ : ∀ (j : ℕ) (u : K), ‖u - 1‖ ≤ ε ^ (j + 2) → ‖ψ u - 1‖ ≤ δ ^ (j + 2)) (j : ℕ) {z : R} (hz : ‖z‖ ≤ 1)
    (h : ∀ n, Bd ε n (ε ^ (j + 1)) fun k => u k - 1) (s : ∀ k, ‖ψ (u k) - z‖ ≤ δ ^ (j + 1)) :
    Bd δ n (δ ^ (j + 1)) fun k => ψ (u k) - z := by
  induction n generalizing j z u with
  | zero => trivial
  | succ n ih =>
    refine ⟨s, fun i => ?_⟩
    have lt := fun k => ((h 1).1 k).trans_lt (pow_lt_one₀ e0 e1 j.succ_ne_zero)
    have u0 : ∀ k, u k ≠ 0 := fun k h => by simpa [h] using lt k
    have q : ∀ n, Bd ε n (ε ^ (j + 2)) fun k => u (k + .single i 1) / u k - 1 := fun n =>
      (((h (n + 1)).2 i).mul (((h n).of_sub e0 (pow_le_one₀ e0 e1.le) norm_one.le).inv fun k => norm_unit (lt k))).congr (by ring)
        fun k => by field_simp [u0]; ring
    refine (((ih j hz h s).of_sub d0 (pow_le_one₀ d0 d1) hz).mul (ih (j + 1) norm_one.le q fun k => hψ j _ ((q 1).1 k))).congr (by ring) fun k => ?_
    rw [mul_sub, ← mul _ _ (lt k) (((q 1).1 k).trans_lt (pow_lt_one₀ e0 e1 (by simp))), mul_div_cancel₀ _ (u0 k)]; ring

end Bd

variable [NormOneClass R]

variable (I R n) in
def ring (h0 : 0 ≤ δ) : Subring ((I →₀ ℕ) → R) where
  carrier := {f | Bd δ n 1 f}
  zero_mem' := Bd.const h0 (a := 0) (by simp)
  one_mem' := Bd.const h0 norm_one.le
  add_mem' := Bd.add
  mul_mem' a b := (Bd.mul a b).congr (one_mul 1) fun _ => rfl
  neg_mem' a := (Bd.mul a (.const h0 (a := -1) le_rfl)).congr (by simp) (by simp)

theorem Bd.det (h0 : 0 ≤ δ) {J : Type} [Fintype J] [DecidableEq J] {A : (I →₀ ℕ) → Matrix J J R} (h : ∀ r c, Bd δ n 1 (A · r c)) :
    Bd δ n 1 fun k => (A k).det :=
  Bd.congr (Matrix.det (R := ring I R n h0) (.of fun r c => ⟨_, h r c⟩)).2 rfl fun k =>
    ((Pi.evalRingHom _ k).comp (ring I R n h0).subtype).map_det _

theorem exists_pow_sub {a b : R} (ha : ‖a - 1‖ ≤ c) (hb : ‖b - 1‖ ≤ c) (c1 : c ≤ 1) (n : ℕ) :
    ∃ r, ‖r‖ ≤ c ∧ a ^ n - b ^ n = (n + r) * (a - b) := by
  let S : Submonoid R := ⟨⟨{x | ‖x - 1‖ ≤ c}, fun {x y} hx hy => by
    have := add_le (add_le hx hy) ((norm_mul_le_of_le hx (le_trans hy c1)).trans_eq (mul_one c))
    exact (congrArg norm (by ring)).trans_le this⟩, by simpa using (norm_nonneg _).trans ha⟩
  exact ⟨∑ i ∈ .range n, (a ^ i * b ^ (n - 1 - i) - 1), IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans ha)
    fun i _ => S.mul_mem (S.pow_mem ha _) (S.pow_mem hb _), by simp [geom_sum₂_mul]⟩

theorem exists_root [CompleteSpace K] (c0 : 0 ≤ c) (lt : c < ‖(n : K)‖) {a : K} (h : ‖a - 1‖ ≤ c * ‖(n : K)‖) :
    ∃ v : K, ‖v - 1‖ ≤ c ∧ v ^ n = a := by
  have n0 := c0.trans_lt lt
  have n1 := norm_pos_iff.1 n0
  let f := fun v : K => v - (v ^ n - a) / n
  have lip : ∀ v w, ‖v - 1‖ ≤ c → ‖w - 1‖ ≤ c → ‖f v - f w‖ ≤ c / ‖(n : K)‖ * ‖v - w‖ := fun v w hv hw => by
    obtain ⟨r, hr, e⟩ := exists_pow_sub hv hw (lt.le.trans (IsUltrametricDist.norm_natCast_le_one K n)) n
    rw [show f v - f w = -r / n * (v - w) by simp only [f]; field_simp; linear_combination -e, norm_mul, norm_div, norm_neg]; gcongr
  have o : ‖(1 : K) - 1‖ ≤ c := by simpa
  have k := (div_lt_one n0).2 lt
  have m : Set.MapsTo f {v | ‖v - 1‖ ≤ c} {v | ‖v - 1‖ ≤ c} := fun v hv => by
    simpa using add_le (b := f 1 - 1) ((lip v 1 hv o).trans ((mul_le_of_le_one_left (norm_nonneg _) k.le).trans hv))
      (by simpa [f, div_le_iff₀ n0, norm_sub_rev 1 a])
  obtain ⟨v, hv, e, -⟩ := ContractingWith.exists_fixedPoint' (K := ⟨c / ‖(n : K)‖, by positivity⟩)
    (isClosed_le (by fun_prop) continuous_const).isComplete m
    ⟨k, .of_dist_le_mul fun v w => by simp only [Subtype.dist_eq, dist_eq_norm]; exact lip v w v.2 w.2⟩ o (edist_ne_top _ _)
  exact ⟨v, hv, by simpa [f, n1, sub_eq_zero] using e.eq⟩

end ArtinSoluble.L.Vec.Smooth
