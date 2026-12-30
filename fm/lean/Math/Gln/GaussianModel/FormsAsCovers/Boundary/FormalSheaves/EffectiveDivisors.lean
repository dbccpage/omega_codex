import Gln.GaussianModel.FormsAsCovers.Boundary.Basic
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.RadonMeasures

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Support
variable {P : Type} {n : ℕ} {S : Support P n} {u v H : P → ℝ} {l m : Multiset (P → ℝ)}

section
variable {E E' : Type*} [AddCommGroup E] [AddCommGroup E'] {f g : Multiset (P → ℝ) → E}

def split (u : P → ℝ) (F : (Multiset (P → ℝ) → E) →+ E) : (Multiset (P → ℝ) → E) →+ E :=
  F.comp (.mk' (fun f m => f (u⁺ ::ₘ m) - f (u⁻ ::ₘ m)) fun _ _ => funext fun _ => add_sub_add_comm ..)

instance : LeftCommutative (split (P := P) (E := E)) := ⟨fun u v F => AddMonoidHom.ext fun f => congrArg F <| funext fun m => by
  simp only [AddMonoidHom.mk'_apply, Multiset.cons_swap u⁺, Multiset.cons_swap u⁻]; abel⟩

def expand (l : Multiset (P → ℝ)) : (Multiset (P → ℝ) → E) →+ E := l.foldr split (Pi.evalAddMonoidHom _ 0)

@[simp] theorem expand_zero : expand 0 f = f 0 := rfl

@[simp] theorem expand_cons : expand (u ::ₘ l) f = expand l fun m => f (u⁺ ::ₘ m) - f (u⁻ ::ₘ m) := by rw [expand, Multiset.foldr_cons]; rfl

theorem map_expand (φ : E →+ E') : φ (expand l f) = expand l fun m => φ (f m) := by
  induction l using Multiset.induction generalizing f <;> simp [*]

variable [Divisors P]

def Support.Eff (S : Support P n) (l : Multiset (P → ℝ)) : Prop := ∀ u ∈ l, S.IsDiv u ∧ 0 ≤ u

theorem Support.Eff.cons (h : S.Eff l) (d : S.IsDiv u) (p : 0 ≤ u) : S.Eff (u ::ₘ l) := Multiset.forall_mem_cons.2 ⟨⟨d, p⟩, h⟩

theorem Support.Eff.pos (h : S.Eff l) (d : S.IsDiv u) : S.Eff (u⁺ ::ₘ l) := h.cons (d.sup .zero) (posPart_nonneg u)

theorem Support.Eff.neg (h : S.Eff l) (d : S.IsDiv u) : S.Eff (u⁻ ::ₘ l) := h.pos d.neg

theorem Support.Eff.add (h : S.Eff l) (k : S.Eff m) : S.Eff (l + m) := fun u e => (Multiset.mem_add.1 e).elim (h u) (k u)

omit [Divisors P] in
theorem Under.pos (h : Under m l) (u) : Under (u⁺ ::ₘ m) (u ::ₘ l) := h.cons 1 fun p => by change |max (u p) 0| ≤ _; grind

omit [Divisors P] in
theorem Under.neg (h : Under m l) (u) : Under (u⁻ ::ₘ m) (u ::ₘ l) := h.cons 1 fun p => by change |max (-u p) 0| ≤ _; grind

theorem expand_congr (d : ∀ u ∈ l, S.IsDiv u) (h : ∀ m, S.Eff m → Under m l → f m = g m) : expand l f = expand l g := by
  induction l using Multiset.induction generalizing f g with
  | empty => exact h 0 (by simp [Eff]) .rfl
  | cons u l ih =>
    obtain ⟨a, d⟩ := Multiset.forall_mem_cons.1 d
    simpa only [expand_cons] using ih d fun m e le => congrArg₂ _ (h _ (e.pos a) (le.pos u)) (h _ (e.neg a) (le.neg u))

end

variable [Divisors P] {E : Type*} [Values E]

structure IsPositive (S : Support P n) (f : Multiset (P → ℝ) → E) : Prop where
  add {u v : P → ℝ} {l : Multiset _} : S.Eff (u ::ₘ l) → S.Eff (v ::ₘ l) → S.Vertical (u ::ₘ l) → S.Vertical (v ::ₘ l) → f ((u + v) ::ₘ l) = f (u ::ₘ l) + f (v ::ₘ l)
  null {l : Multiset _} : S.Eff l → S.Null l → f l = 0
  flat {u v : P → ℝ} {l : Multiset _} : S.Eff l → S.Vertical l → IsConvex u → IsConvex v → S.Null ((u + v) ::ₘ l) → f (u⁺ ::ₘ l) = f (u⁻ ::ₘ l)
  bound {a} : a ∈ S.cells → ∀ (k : ℕ) (R : ℝ) (H : P → ℝ), ∃ C : E, ∀ l m, (l + m).card ≤ k → (∀ u ∈ l, 0 ≤ u) → S.Within a R l →
    (∀ u ∈ l + m, S.Dom H u) → |expand m fun x => f (l + x)| ≤ C

omit [Divisors P] in
theorem Support.Vertical.add : S.Vertical (u ::ₘ l) → S.Vertical (v ::ₘ l) → S.Vertical ((u + v) ::ₘ l) := by
  rintro ⟨a, ma, R, Z, s, h⟩ ⟨b, mb, R', Z', s', k⟩
  obtain ⟨c, mc, la, lb⟩ := S.directed a ma b mb
  refine ⟨c, mc, |R| + |R'|, _, s.abs.add s'.abs, fun p => ?_⟩
  have le (R) (Z : P → ℝ) : (R • S.band + Z) p ≤ |R| * S.band p + |Z p| ∧ 0 ≤ |R| * S.band p + |Z p| :=
    have := S.band_nonneg p; ⟨add_le_add (mul_le_mul_of_nonneg_right (le_abs_self R) this) (le_abs_self _), by positivity⟩
  have x := le R Z
  have y := le R' Z'
  rw [show ((|R| + |R'|) • S.band + (|Z| + |Z'|)) p = |R| * S.band p + |Z p| + (|R'| * S.band p + |Z' p|) by simp; ring]
  replace h := h p
  replace k := k p
  simp only [Multiset.mem_cons, exists_eq_or_imp] at h k ⊢
  obtain h | h | ⟨w, m, h⟩ := h
  · exact .inl (by linarith [la p])
  · exact k.imp (fun _ => by linarith [lb p]) (.imp (fun _ => (abs_add_le ..).trans (by linarith)) (.imp fun _ => .imp_right fun _ => by linarith))
  · exact .inr (.inr ⟨w, m, by linarith⟩)

omit [Divisors P] in
theorem Values.linear (f : ℝ →+ E) {C : E} (b : ∀ r ∈ Set.Icc (0 : ℝ) 1, |f r| ≤ C) (r) : f r = r • f 1 := by
  refine sub_eq_zero.1 (Values.eq_zero (y := |C| + |f 1|) fun ε p => ?_)
  obtain ⟨k, lt⟩ := exists_nat_gt ε⁻¹
  have q := (inv_pos.2 p).trans lt
  have m : Int.fract (k * r) ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have e : (k : ℝ) • (f r - r • f 1) = f (Int.fract (k * r)) + (-Int.fract (k * r)) • f 1 := by
    rw [Int.fract, map_sub, show f (⌊k * r⌋ : ℤ) = (⌊k * r⌋ : ℝ) • f 1 by simp [← map_intCast_smul f ℝ ℝ],
      show f (k * r) = (k : ℝ) • f r from map_natCast_smul f ℝ ℝ k r]
    module
  grw [← inv_smul_smul₀ q.ne' (f r - _), e, abs_smul_le, abs_add_le, abs_smul_le, abs_neg, abs_of_nonneg m.1, b _ m, le_abs_self C, m.2, one_smul,
    abs_of_pos (inv_pos.2 q), inv_lt_of_inv_lt₀ p lt]
  all_goals first | rw [abs_abs] | exact abs_nonneg _ | exact add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem exists_dom (d : ∀ u ∈ l, S.IsDiv u) : ∃ H, S.Convex H ∧ ∀ u ∈ l, S.Dom H u := by
  induction l using Multiset.induction with
  | empty => exact ⟨0, .of_convex .zero, by simp⟩
  | cons u l ih =>
    obtain ⟨a, d⟩ := Multiset.forall_mem_cons.1 d
    obtain ⟨⟨H, c, h⟩, K, k⟩ := And.intro (ih d) a.exists_dom
    exact ⟨H + K, c.add k.convex, Multiset.forall_mem_cons.2 ⟨add_comm K H ▸ k.add_convex c, fun v m => (h v m).add_convex k.convex⟩⟩

namespace IsPositive
variable {f : Multiset (P → ℝ) → E} (h : IsPositive S f)
include h

theorem expand_add (a : S.Proper (u ::ₘ l)) (b : S.Proper (v ::ₘ l)) : expand ((u + v) ::ₘ l) f = expand (u ::ₘ l) f + expand (v ::ₘ l) f := by
  obtain ⟨du, d⟩ := Multiset.forall_mem_cons.1 a.1
  have dv := b.1 v (by simp)
  simp only [expand_cons, ← map_add]
  refine expand_congr d fun m e le => ?_
  let G (w) := S.Eff (w ::ₘ m) ∧ S.Vertical (w ::ₘ m)
  have parts {w} (d : S.IsDiv w) (k : S.Vertical (w ::ₘ l)) : G w⁺ ∧ G w⁻ :=
    ⟨⟨e.pos d, isLower_vertical k (le.pos w)⟩, e.neg d, isLower_vertical k (le.neg w)⟩
  have three {x y z} (a : G x) (b : G y) (c : G z) : f ((x + y + z) ::ₘ m) = f (x ::ₘ m) + f (y ::ₘ m) + f (z ::ₘ m) := by
    have p := a.1 x (by simp)
    have q := b.1 y (by simp)
    rw [h.add (e.cons (p.1.add q.1) (add_nonneg p.2 q.2)) c.1 (a.2.add b.2) c.2, h.add a.1 b.1 a.2 b.2]
  have x := parts du a.2
  have y := parts dv b.2
  have z := parts (du.add dv) (a.2.add b.2)
  have k := three z.1 x.2 y.2
  rw [show (u + v)⁺ + u⁻ + v⁻ = (u + v)⁻ + u⁺ + v⁺ by
    linear_combination posPart_sub_negPart (u + v) - posPart_sub_negPart u - posPart_sub_negPart v, three z.2 x.1 y.1] at k
  rw [Pi.add_apply]; linear_combination (norm := abel) -k

theorem expand_eff (e : S.Eff l) (d : ∀ u ∈ m, S.IsDiv u) {k} (ek : S.Eff k) : expand (l + m) (fun x => f (k + x)) = expand m fun x => f (k + l + x) := by
  induction l using Multiset.induction generalizing k with
  | empty => simp
  | cons u l ih =>
    obtain ⟨a, e⟩ := Multiset.forall_mem_cons.1 e
    rw [Multiset.cons_add, expand_cons, Multiset.add_cons, ← Multiset.cons_add, ← ih e (ek.cons a.1 a.2)]
    refine expand_congr (S := S) (fun v mem => (Multiset.mem_add.1 mem).elim (e v · |>.1) (d v)) fun x ex _ => ?_
    rw [posPart_eq_self.2 a.2, negPart_eq_zero.2 a.2, h.null (ek.add (ex.cons .zero le_rfl)) (null_of_small .zero (by simp))]; simp

theorem expand_le {a} (c : a ∈ S.cells) (k R H) : ∃ C : E, ∀ l m, (l + m).card ≤ k → (∀ u ∈ l, 0 ≤ u) → S.Within a R l →
    (∀ u ∈ l + m, S.Dom H u) → |expand (l + m) f| ≤ C := (h.bound c k R H).imp fun _ b l m le p w d => by
  have := h.expand_eff (l := l) (m := m) (k := 0) (fun u e => ⟨(d u (by simp [e])).isDiv, p u e⟩) (fun u e => (d u (by simp [e])).isDiv) (by simp [Eff])
  simp only [zero_add] at this
  exact this ▸ b l m le p w d

theorem expand_smul (r : ℝ) (a : S.Proper (u ::ₘ l)) : expand ((r • u) ::ₘ l) f = r • expand (u ::ₘ l) f := by
  obtain ⟨du, d⟩ := Multiset.forall_mem_cons.1 a.1
  have pr (r : ℝ) : S.Proper ((r • u) ::ₘ l) := ⟨Multiset.forall_mem_cons.2 ⟨du.smul r, d⟩, isLower_vertical a.2 (Under.rfl.cons |r| (by simp))⟩
  let B : AddSubgroup (Set.Icc (0 : ℝ) 1 → E) :=
    { carrier := {g | ∃ C, ∀ r, |g r| ≤ C}
      zero_mem' := ⟨0, by simp⟩
      add_mem' a b := ⟨_, fun r => (abs_add_le ..).trans (add_le_add (a.choose_spec r) (b.choose_spec r))⟩
      neg_mem' a := by simpa using a }
  have bd {w m} (e : S.Eff (w ::ₘ m)) (v : S.Vertical (w ::ₘ m)) : (fun r => f ((r.1 • w) ::ₘ m)) ∈ B := by
    obtain ⟨c, mem, R, Z, s, k⟩ := v
    obtain ⟨H, -, dom⟩ := exists_dom (e · · |>.1)
    rw [Eff, Multiset.forall_mem_cons] at e
    rw [Multiset.forall_mem_cons] at dom
    refine (h.bound mem (m.card + 1) R H).imp fun C b r => ?_
    simpa using b ((r.1 • w) ::ₘ m) 0 (by simp) (Multiset.forall_mem_cons.2 ⟨smul_nonneg r.2.1 e.1.2, (e.2 · · |>.2)⟩)
      ⟨Z, s, fun p => (k p).imp_right <| by
        simp only [Multiset.mem_cons, exists_eq_or_imp, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg r.2.1]
        exact .imp_left (mul_le_of_le_one_left (abs_nonneg _) r.2.2).trans⟩
      (by simpa using ⟨by simpa using dom.1.smul ((abs_of_nonneg r.2.1).trans_le r.2.2), dom.2⟩)
  obtain ⟨C, b⟩ : expand l (fun m (r : Set.Icc (0 : ℝ) 1) => f ((r.1 • u⁺) ::ₘ m) - f ((r.1 • u⁻) ::ₘ m)) ∈ B := by
    rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_expand, expand_congr (g := 0) d, map_zero]
    exact fun m e le => (QuotientAddGroup.eq_zero_iff _).2
      (sub_mem (bd (e.pos du) (isLower_vertical a.2 (le.pos u))) (bd (e.neg du) (isLower_vertical a.2 (le.neg u))))
  simpa only [AddMonoidHom.mk'_apply, one_smul] using Values.linear (C := C)
    (.mk' (fun r => expand ((r • u) ::ₘ l) f) fun r s => by rw [add_smul, h.expand_add (pr r) (pr s)]) (fun r m => by
      have p (u : P → ℝ) : (r • u)⁺ = r • u⁺ := funext fun p => by simpa [posPart] using (mul_max_of_nonneg (u p) 0 m.1).symm
      convert b ⟨r, m⟩ using 2
      refine Eq.trans ?_ (map_expand (Pi.evalAddMonoidHom (fun _ => E) (⟨r, m⟩ : Set.Icc (0 : ℝ) 1))).symm
      simp only [AddMonoidHom.mk'_apply, expand_cons, ← posPart_neg, ← smul_neg, p]; rfl) r

def degree : Degree S E where
  deg l := expand l f
  add := h.expand_add
  smul := h.expand_smul
  null d z := (expand_congr (g := 0) d fun _ e le => h.null e (isLower_null z le)).trans (map_zero _)
  flat p a b z := expand_cons.trans <| (expand_congr (g := 0) p.1 fun _ e le =>
    sub_eq_zero.2 (h.flat e (isLower_vertical p.2 le) a b (isLower_null z (le.cons 1 (by simp))))).trans (map_zero _)
  bound := h.expand_le

end IsPositive
end FormsAsCovers.Boundary
