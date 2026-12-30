import Gln.GaussianModel.FormsAsCovers.Boundary.Basic
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.RadonMeasures

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Limit Support Set
variable {n : ℕ} {P : Type} {E : Type*} [Values E] {S : Support P n} {u v ω g H Z : P → ℝ} {l l' : Multiset (P → ℝ)} {V W : Set (P → ℝ)}

structure IsWeights (W : Set (P → ℝ)) : Prop where
  const (r : ℝ) : (fun _ => r) ∈ W
  add {u v : P → ℝ} : u ∈ W → v ∈ W → u + v ∈ W
  mul {u v : P → ℝ} : u ∈ W → v ∈ W → u * v ∈ W
  sup {u v : P → ℝ} : u ∈ W → v ∈ W → u ⊔ v ∈ W
  bounded {u : P → ℝ} : u ∈ W → ∃ B, ∀ p, |u p| ≤ B

def clampUnit (x : ℝ) : ℝ := if x ≤ 0 then 0 else if 1 ≤ x then 1 else x

theorem clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Icc 0 1 := by unfold clampUnit; grind

namespace IsWeights
variable (h : IsWeights W)
include h

theorem smul (r : ℝ) (m : u ∈ W) : r • u ∈ W := h.mul (h.const r) m

theorem sub (a : u ∈ W) (b : v ∈ W) : u - v ∈ W := by simpa [sub_eq_add_neg] using h.add a (h.smul (-1) b)

theorem clampUnit_mem (m : u ∈ W) : (fun p => clampUnit (u p)) ∈ W := by
  convert h.sub (h.sup m (h.const 0)) (h.sup (h.sub m (h.const 1)) (h.const 0)) using 1
  ext p; simp only [Half.clampUnit, Pi.sub_apply, Pi.sup_apply]; grind

end IsWeights

theorem form_eq_zero (hW : IsWeights W) (hV : IsWeights V) (sub : V ⊆ W) {A : (P → ℝ) → (P → ℝ) → E} {C : E}
    (left : ∀ a ∈ W, ∀ b ∈ W, ∀ g ∈ V, ∀ r : ℝ, A (r • a + b) g = r • A a g + A b g)
    (right : ∀ ω ∈ W, ∀ a ∈ V, ∀ b ∈ V, ∀ r : ℝ, A ω (r • a + b) = r • A ω a + A ω b)
    (one : ∀ ω ∈ W, A ω 1 = 0) (apart : ∀ ω ∈ W, ∀ g ∈ V, (∀ p, ω p = 0 ∨ g p = 0) → A ω g = 0)
    (bound : ∀ ω ∈ W, ∀ g ∈ V, (∀ p, ω p ∈ Icc 0 1) → (∀ p, g p ∈ Icc 0 1) → |A ω g| ≤ C) (a : ω ∈ W) (b : g ∈ V) : A ω g = 0 := by
  have affine {ω g f} (a : ω ∈ W) (b : g ∈ V) (d : f ∈ V) (r s : ℝ) (e : ∀ p, ω p = 0 ∨ g p = r * f p + s) : A ω g = r • A ω f := by
    have m := hV.sub (hV.sub b (hV.smul r d)) (hV.smul s (hV.const 1))
    have := right ω a f d _ (hV.add (hV.smul s (hV.const 1)) m) r
    rw [right ω a _ (hV.const 1) _ m, apart ω a _ m fun p => (e p).imp_right (by simp +contextual)] at this
    simpa [← Pi.one_def, one ω a] using this
  have split {ω g s} (a : ω ∈ W) (b : g ∈ V) (d : s ∈ V) : A ω g = A (s * ω) g + A ((1 - s) * ω) g := by
    simpa [← add_mul] using left _ (hW.mul (sub d) a) ((1 - s) * ω) (hW.mul (sub (hV.sub (hV.const 1) d)) a) g b 1
  have fold {ω g} (a : ω ∈ W) (b : g ∈ V) (t : ℝ) (e : ∀ p, ω p = 0 ∨ 9 * g p - t ∈ Icc 0 3 ∪ Icc 4 7) :
      ∃ f ∈ V, (∀ p, f p ∈ Icc 0 1) ∧ A ω g = (3⁻¹ : ℝ) • A ω f := by
    have x := hV.sub (hV.smul 9 b) (hV.const t)
    have σ := hV.clampUnit_mem (hV.sub x (hV.const 3))
    have f := hV.clampUnit_mem (hV.smul 3⁻¹ (hV.sub x (hV.smul 4 σ)))
    refine ⟨_, f, fun _ => clampUnit_mem_Icc _, ?_⟩
    rw [split a b σ, split a f σ, smul_add]
    refine congrArg₂ _ (affine (hW.mul (sub σ) a) b f _ ((t + 4) / 9) fun p => ?_)
      (affine (hW.mul (sub (hV.sub (hV.const 1) σ)) a) b f _ (t / 9) fun p => ?_) <;>
    · have e := e p
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_eq_zero, mem_union, mem_Icc, clampUnit] at e ⊢
      clear * - e; grind
  have small (k : ℕ) : ∀ ω ∈ W, ∀ g ∈ V, (∀ p, ω p ∈ Icc 0 1) → (∀ p, g p ∈ Icc 0 1) → |A ω g| ≤ (2 / 3 : ℝ) ^ k • C := by
    induction k with
    | zero => simpa only [pow_zero, one_smul]
    | succ k ih =>
      intro ω a g b hω hg
      have r (t : ℝ) := hV.clampUnit_mem (hV.sub (hV.smul 9 b) (hV.const t))
      obtain ⟨s, d, hs⟩ : ∃ s ∈ V, ∀ p, s p ∈ Icc 0 1 ∧ (s p = 0 ∨ 9 * g p - 2 ∈ Icc 0 3 ∪ Icc 4 7) ∧ (1 - s p = 0 ∨ 9 * g p - 0 ∈ Icc 0 3 ∪ Icc 4 7) :=
        ⟨_, hV.add (hV.sub (r 2) (r 4)) (r 6), fun p => by
          have e := hg p
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mem_union, mem_Icc, clampUnit] at e ⊢
          clear * - e; split_ifs <;> grind⟩
      have step {s} (d : s ∈ V) (m : ∀ p, s p ∈ Icc 0 1) (t : ℝ) (e : ∀ p, s p = 0 ∨ 9 * g p - t ∈ Icc 0 3 ∪ Icc 4 7) :
          |A (s * ω) g| ≤ (3⁻¹ : ℝ) • (2 / 3 : ℝ) ^ k • C := by
        obtain ⟨f, x, y, z⟩ := fold (hW.mul (sub d) a) b t fun p => (e p).imp_left (mul_eq_zero_of_left · _)
        grw [z, Values.abs_smul_le, ih _ (hW.mul (sub d) a) f x (fun p => unitInterval.mul_mem (m p) (hω p)) y, abs_of_pos (by positivity)]
      grw [split a b d, abs_add_le, step d (fun p => (hs p).1) 2 fun p => (hs p).2.1,
        step (s := 1 - s) (hV.sub (hV.const 1) d) (fun p => Icc.one_sub_mem (hs p).1) 0 fun p => (hs p).2.2]
      exact le_of_eq (by module)
  have scale {W : Set (P → ℝ)} {u} (h : IsWeights W) (m : u ∈ W) : ∃ v ∈ W, (∀ p, v p ∈ Icc 0 1) ∧ ∃ r s : ℝ, u = r • v + (s • 1 + 1) := by
    obtain ⟨B, l⟩ := h.bounded m
    refine ⟨_, h.smul (2 * (|B| + 1))⁻¹ (h.add m (h.const (|B| + 1))), fun p => ?_, 2 * (|B| + 1), -(|B| + 2), funext fun p => by dsimp; field_simp; ring⟩
    have := abs_le.1 ((l p).trans (le_abs_self B))
    exact ⟨mul_nonneg (by positivity) (by dsimp; linarith), inv_mul_le_one_of_le₀ (by dsimp; linarith) (by positivity)⟩
  obtain ⟨f, d, hf, r, s, e⟩ := scale hV b
  have zero {ω} (a : ω ∈ W) (m : ∀ p, ω p ∈ Icc 0 1) : A ω f = 0 := Values.eq_zero (y := |C|) fun ε hε => by
    obtain ⟨k, lt⟩ := exists_pow_lt_of_lt_one hε (y := 2 / 3) (by norm_num)
    exact (small k ω a f d m hf).trans (smul_le_smul lt.le (le_abs_self _) (by positivity) (abs_nonneg _))
  rw [affine a b d r (s + 1) fun p => .inr (by simp [e])]
  obtain ⟨v, x, hv, r, s, rfl⟩ := scale hW a
  have o : 1 ∈ W := hW.const 1
  simp [left v x _ (hW.add (hW.smul s o) o) f d, left 1 o 1 o f d, zero x hv, zero o]

theorem vertical_of_le (h : S.Vertical l) (s : Small S.chain Z) (le : ∀ u ∈ l, ∀ p, ∃ v ∈ l', |v p| ≤ |u p| + |Z p|) : S.Vertical l' := by
  obtain ⟨a, m, R, Y, y, k⟩ := h
  refine ⟨a, m, R, _, y.add s.abs, fun p => (k p).imp (·.trans (by simp)) fun ⟨u, m, k⟩ => (le u m p).imp fun v => .imp_right (·.trans ?_)⟩
  simpa [← add_assoc] using k

variable [Divisors P] (I : Degree S E)

theorem proper_cons (h : S.Proper l) (d : S.IsDiv u) : S.Proper (u ::ₘ l) :=
  ⟨Multiset.forall_mem_cons.2 ⟨d, h.div⟩, isLower_vertical h.vertical (.of_subset (Multiset.subset_cons ..))⟩

theorem proper_of_le (h : S.Proper (u ::ₘ l)) (d : S.IsDiv v) (C : ℝ) (le : ∀ p, |v p| ≤ C * |u p|) : S.Proper (v ::ₘ l) :=
  ⟨Multiset.forall_mem_cons.2 ⟨d, (Multiset.forall_mem_cons.1 h.div).2⟩, isLower_vertical h.vertical (Under.rfl.cons C le)⟩

theorem proper_of_nonneg (h : S.Proper (u ::ₘ l)) (d : S.IsDiv v) (o : 0 ≤ v) (le : v ≤ u) : S.Proper (v ::ₘ l) :=
  proper_of_le h d 1 fun p => by simpa using abs_le_abs_of_nonneg (o p) (le p)

theorem proper_swap (h : S.Proper (u ::ₘ v ::ₘ l)) : S.Proper (v ::ₘ u ::ₘ l) := Multiset.cons_swap u v l ▸ h

theorem deg_congr (h : S.Proper (u ::ₘ l)) (d : S.IsDiv v) (z : S.Null ((v - u) ::ₘ l)) : I.deg (v ::ₘ l) = I.deg (u ::ₘ l) := by
  have D := Multiset.forall_mem_cons.2 ((Multiset.forall_mem_cons.1 h.div).imp_left d.sub)
  simpa [I.null D z] using I.add h ⟨D, z.vertical⟩

theorem exists_deg_le {e₀ : Multiset (P → ℝ)} (h : S.Proper (e₀ + l)) (c : S.Convex H) (k : ℕ) : ∃ C, ∀ e m, (e + m).card ≤ k → (∀ v ∈ e, 0 ≤ v) →
    (∀ u ∈ e₀, ∃ v ∈ e, v ≤ u) → (∀ v ∈ e + m, S.Dom H v) → |I.deg (e + m + l)| ≤ C := by
  induction l using Multiset.induction_on generalizing e₀ H k with
  | empty =>
    obtain ⟨a, mem, R, Z, s, A⟩ := h.vertical
    refine (I.bound mem k R H).imp fun C B e m card o le d => ?_
    simpa using B e m card o ⟨Z, s, fun p => (A p).imp_right fun ⟨u, x, y⟩ =>
      (le u (by simpa using x)).imp fun v z => ⟨z.1, (abs_le_abs_of_nonneg (o v z.1 p) (z.2 p)).trans y⟩⟩ d
  | cons u l ih =>
    rw [Multiset.add_cons] at h
    have part {v} (d : S.IsDiv v) (o : 0 ≤ v) (le : v ≤ |u|) : ∃ C, ∀ e m, (e + m).card ≤ k → (∀ v ∈ e, 0 ≤ v) → (∀ u ∈ e₀, ∃ v ∈ e, v ≤ u) →
        (∀ v ∈ e + m, S.Dom H v) → S.Proper (v ::ₘ (e + m + l)) ∧ |I.deg (v ::ₘ (e + m + l))| ≤ C := by
      obtain ⟨K, D⟩ := d.exists_dom
      have Q := proper_of_le h d 1 fun p => by simpa [abs_of_nonneg (o p)] using le p
      refine (ih (e₀ := v ::ₘ e₀) (by rwa [Multiset.cons_add]) (c.add D.convex) (k + 1)).imp fun C B e m card pos le dom => ⟨⟨?_, ?_⟩, ?_⟩
      · have := fun v m => (dom v m).isDiv
        have := Q.div
        simp only [Multiset.mem_cons, Multiset.mem_add] at *; grind
      · refine isLower_vertical Q.vertical (.cons (.add (fun u x => (le u x).imp fun v z => ⟨by simp [z], 1, fun p => ?_⟩) .rfl) 1 (by simp))
        simpa using abs_le_abs_of_nonneg (pos v z.1 p) (z.2 p)
      · simp only [← Multiset.cons_add]
        refine B _ m (by simpa using card) (Multiset.forall_mem_cons.2 ⟨o, pos⟩)
          (Multiset.forall_mem_cons.2 ⟨by simp, fun u x => (le u x).imp fun _ => .imp_left Multiset.mem_cons_of_mem⟩) ?_
        rw [Multiset.cons_add]
        exact Multiset.forall_mem_cons.2 ⟨add_comm K H ▸ D.add_convex c, fun v x => (dom v x).add_convex D.convex⟩
    have d := h.div u (by simp)
    obtain ⟨A, a⟩ := part (d.sup .zero) le_sup_right (sup_le (le_abs_self _) (abs_nonneg _))
    obtain ⟨B, b⟩ := part (d.neg.sup .zero) le_sup_right (sup_le (neg_le_abs _) (abs_nonneg _))
    refine ⟨A + B, fun e m card pos le dom => ?_⟩
    obtain ⟨x, a⟩ := a e m card pos le dom
    obtain ⟨y, b⟩ := b e m card pos le dom
    have := I.add x (proper_of_le y ((d.neg.sup .zero).smul (-1)) 1 (by simp))
    rw [I.smul _ y, show u ⊔ 0 + (-1 : ℝ) • (-u ⊔ 0) = u by ext; simp [← sub_eq_add_neg]] at this
    grw [Multiset.add_cons, this, abs_add_le, neg_one_smul, abs_neg, a, b]

variable (S) in
def Weighs (W : Set (P → ℝ)) (u : P → ℝ) : Prop := ∀ v, S.IsDiv v → 0 ≤ v → v ≤ u → ∃ H, ∀ ω ∈ W, (∀ p, |ω p| ≤ 1) → S.Dom H (ω * v)

theorem Weighs.mono (h : Weighs S W u) (le : v ≤ u) : Weighs S W v := fun _ d o l => h _ d o (l.trans le)

theorem Weighs.isDiv (h : Weighs S W u) (hW : IsWeights W) (d : S.IsDiv u) (o : 0 ≤ u) (m : ω ∈ W) : S.IsDiv (ω * u) := by
  obtain ⟨H, D⟩ := h u d o le_rfl
  obtain ⟨B, b⟩ := hW.bounded m
  have z : 0 < max B 1 := by positivity
  simpa [z.ne'] using (D _ (hW.smul (max B 1)⁻¹ m) fun p => by simp [abs_of_pos z, inv_mul_le_one₀ z, b]).isDiv.smul (max B 1)

theorem Weighs.proper (h : Weighs S W u) (hW : IsWeights W) (o : 0 ≤ u) (m : ω ∈ W) (Q : S.Proper (u ::ₘ l)) : S.Proper ((ω * u) ::ₘ l) :=
  have ⟨B, b⟩ := hW.bounded m
  proper_of_le Q (h.isDiv hW (Q.div u (by simp)) o m) B fun p => by grw [Pi.mul_apply, abs_mul, b]

omit [Divisors P] in
theorem null_of_apart (h : ∀ p, u p = 0 ∨ v p = 0) : S.Null (u ::ₘ v ::ₘ l) :=
  have ⟨a, m⟩ := S.nonempty
  ⟨a, m, 0, .zero, fun p => .inr (by rcases h p with h | h <;> simp [h])⟩

theorem deg_move (hW : IsWeights W) (hV : IsWeights V) (sub : V ⊆ W) (wu : Weighs S W u) (wv : Weighs S V v) (ou : 0 ≤ u) (ov : 0 ≤ v)
    (Q : S.Proper (u ::ₘ v ::ₘ l)) (a : ω ∈ W) (b : g ∈ V) : I.deg ((ω * u) ::ₘ (g * v) ::ₘ l) = I.deg ((ω * g * u) ::ₘ v ::ₘ l) := by
  have Q₁ {ω g} (a : ω ∈ W) (b : g ∈ V) := wu.proper hW ou a (proper_swap (wv.proper hV ov b (proper_swap Q)))
  have Q₂ {ω g} (a : ω ∈ W) (b : g ∈ V) := wu.proper hW ou (hW.mul a (sub b)) Q
  have lin {x y l} (r : ℝ) (a : S.Proper (x ::ₘ l)) (b : S.Proper (y ::ₘ l)) : I.deg ((r • x + y) ::ₘ l) = r • I.deg (x ::ₘ l) + I.deg (y ::ₘ l) := by
    rw [I.add (proper_of_le a ((a.div x (by simp)).smul r) |r| (by simp)) b, I.smul r a]
  obtain ⟨H, h⟩ := wu u (Q.div u (by simp)) ou le_rfl
  obtain ⟨K, k⟩ := wv v (Q.div v (by simp)) ov le_rfl
  have cH := (h _ (hW.const 0) (by simp)).convex
  have cK := (k _ (hV.const 0) (by simp)).convex
  obtain ⟨C, B⟩ := exists_deg_le I (e₀ := {u, v}) (l := l) (by simpa) (cH.add cK) 2
  replace B {ω g} (a : ω ∈ W) (b : g ∈ V) (x : ∀ p, ω p ∈ Icc 0 1) (y : ∀ p, g p ∈ Icc 0 1) : |I.deg ((ω * u) ::ₘ (g * v) ::ₘ l)| ≤ C := by
    simpa using B {ω * u, g * v} 0 (by simp) (by simpa using ⟨mul_nonneg (x · |>.1) ou, mul_nonneg (y · |>.1) ov⟩)
      (by simpa using ⟨.inl (mul_le_of_le_one_left ou (x · |>.2)), .inr (mul_le_of_le_one_left ov (y · |>.2))⟩)
      (by simpa using ⟨(h _ a fun p => (abs_of_nonneg (x p).1).trans_le (x p).2).add_convex cK,
        add_comm K H ▸ (k _ b fun p => (abs_of_nonneg (y p).1).trans_le (y p).2).add_convex cH⟩)
  refine sub_eq_zero.1 (form_eq_zero hW hV sub (A := fun ω g => I.deg ((ω * u) ::ₘ (g * v) ::ₘ l) - I.deg ((ω * g * u) ::ₘ v ::ₘ l)) (C := C + C)
    (fun _ a _ a' g b r => ?_) (fun ω a _ b _ b' r => ?_) (by simp) (fun ω a g b z => ?_) (fun ω a g b x y => ?_) a b)
  · simp only [add_mul, smul_mul_assoc, lin r (Q₁ a b) (Q₁ a' b), lin r (Q₂ a b) (Q₂ a' b)]; module
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, lin r (Q₂ a b) (Q₂ a b')]
    rw [Multiset.cons_swap (ω * u), lin r (proper_swap (Q₁ a b)) (proper_swap (Q₁ a b')), Multiset.cons_swap (ω * u), Multiset.cons_swap (ω * u)]; module
  · rw [I.null (Q₁ a b).div (null_of_apart fun p => by rcases z p with h | h <;> simp [h]),
      I.null (Q₂ a b).div (null_of_apart fun p => by simp [z p]), sub_self]
  · grw [sub_eq_add_neg, abs_add_le, abs_neg]
    exact add_le_add (B a b x y) (by simpa using B (g := 1) (hW.mul a (sub b)) (hV.const 1) (fun p => unitInterval.mul_mem (x p) (y p)) (by simp))

theorem deg_two {U} (hW : IsWeights W) (hU : IsWeights U) (hV : IsWeights V) (sU : U ⊆ W) (sV : V ⊆ W) (wu : Weighs S U u) (wv : Weighs S V v)
    (we : Weighs S W (u ⊓ v)) (ou : 0 ≤ u) (ov : 0 ≤ v) (Q : S.Proper (u ::ₘ v ::ₘ l)) (a : ω ∈ U) (b : g ∈ V) :
    I.deg ((ω * u) ::ₘ (g * v) ::ₘ l) = I.deg ((ω * g * (u ⊓ v)) ::ₘ (u ⊔ v) ::ₘ l) := by
  have du := Q.div u (by simp)
  have de := du.inf (Q.div v (by simp))
  have oe := le_inf ou ov
  have o : 0 ≤ u - u ⊓ v := sub_nonneg.2 inf_le_left
  have w' := wu.mono (sub_le_self u oe)
  have Q₁ := proper_of_nonneg Q de oe inf_le_left
  have Q₂ := proper_swap (proper_of_nonneg Q (du.sub de) o (sub_le_self u oe))
  have Q₃ := proper_of_nonneg Q₂ de oe inf_le_right
  have Q₄ := w'.proper hU o a (proper_swap (wv.proper hV ov b Q₂))
  have m := hW.mul (sU a) (sV b)
  have := I.add (we.proper hW oe (sU a) (proper_swap (wv.proper hV ov b (proper_swap Q₁)))) Q₄
  rw [← mul_add, add_sub_cancel] at this
  rw [this, deg_move I hW hV sV we wv oe ov Q₁ (sU a) b, Multiset.cons_swap _ (g * v),
    deg_congr I (v := g * v) (we.proper hW oe (sV b) (proper_swap (w'.proper hU o a (proper_swap Q₃)))) (Q₄.div _ (by simp))
      (null_of_apart fun p => by rcases le_total (u p) (v p) with h | h <;> simp [h]),
    deg_move I hW hU sU we w' oe o Q₃ (sV b) a, mul_comm g, Multiset.cons_swap _ v, Multiset.cons_swap _ (u - _),
    ← I.add (proper_swap (we.proper hW oe m Q₁)) (proper_swap (we.proper hW oe m Q₃)), Multiset.cons_swap]
  congr 3
  linear_combination -inf_add_sup u v

theorem proper_two (ou : 0 ≤ u) (ov : 0 ≤ v) (Q : S.Proper (u ::ₘ v ::ₘ l)) : S.Proper ((u ⊓ v) ::ₘ l) := by
  have D := Q.div
  simp only [Multiset.forall_mem_cons] at D
  refine ⟨Multiset.forall_mem_cons.2 ⟨D.1.inf D.2.1, D.2.2⟩, isLower_vertical Q.vertical ?_⟩
  simp only [Under, Multiset.forall_mem_cons]
  refine ⟨⟨u ⊓ v, by simp, 1, fun p => ?_⟩, ⟨u ⊓ v, by simp, 1, fun p => ?_⟩, Under.of_subset (Multiset.subset_cons ..)⟩ <;>
    exact (abs_le_abs_of_nonneg (le_inf ou ov p) (by simp)).trans_eq (one_mul _).symm

end FormsAsCovers.Boundary.Half
