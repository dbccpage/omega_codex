import Mathlib

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter

structure Index where
  carrier : Type
  𝒰 : Ultrafilter carrier
  U : carrier → ℝ
  one_le (i) : 1 ≤ U i
  tendsto : Tendsto U 𝒰 atTop

namespace Index
instance : CoeSort Index Type := ⟨carrier⟩
variable (I : Index)

def Tame (f : I → ℝ) : Prop := ∀ c > (0 : ℝ), ∀ᶠ i in I.𝒰, |f i| ≤ I.U i ^ c
def Tiny (f : I → ℝ) : Prop := ∃ c > (0 : ℝ), ∀ᶠ i in I.𝒰, |f i| ≤ I.U i ^ (-c)

theorem U_pos (i : I) : 0 < I.U i := one_pos.trans_le (I.one_le i)

theorem tame_const (a : ℝ) : I.Tame fun _ => a := fun _ h =>
  ((tendsto_rpow_atTop h).comp I.tendsto).eventually_ge_atTop _

theorem tiny_zero : I.Tiny fun _ => 0 :=
  ⟨1, one_pos, .of_forall fun i => by rw [abs_zero]; exact (Real.rpow_pos_of_pos (I.U_pos i) _).le⟩

variable {I} {f g : I → ℝ}

theorem Tame.mono (h : I.Tame f) (le : ∀ᶠ i in I.𝒰, |g i| ≤ |f i|) : I.Tame g := fun c hc =>
  (le.and (h c hc)).mono fun _ k => k.1.trans k.2

theorem Tiny.mono (h : I.Tiny f) (le : ∀ᶠ i in I.𝒰, |g i| ≤ |f i|) : I.Tiny g :=
  let ⟨c, hc, h⟩ := h; ⟨c, hc, (le.and h).mono fun _ k => k.1.trans k.2⟩

theorem Tame.mul (h : I.Tame f) (k : I.Tame g) : I.Tame fun i => f i * g i := fun c hc => by
  filter_upwards [h _ (half_pos hc), k _ (half_pos hc)] with i a b
  rw [abs_mul, ← add_halves c, Real.rpow_add (I.U_pos i)]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

theorem Tame.mul_tiny (h : I.Tame f) (k : I.Tiny g) : I.Tiny fun i => f i * g i := by
  obtain ⟨c, hc, k⟩ := k
  refine ⟨_, half_pos hc, ?_⟩
  filter_upwards [h _ (half_pos hc), k] with i a b
  rw [abs_mul, show -(c / 2) = c / 2 + -c by ring, Real.rpow_add (I.U_pos i)]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

private theorem abs_add_cases (f g : I → ℝ) :
    (∀ᶠ i in I.𝒰, |f i + g i| ≤ |2 * f i|) ∨ ∀ᶠ i in I.𝒰, |f i + g i| ≤ |2 * g i| :=
  Ultrafilter.eventually_or.1 <| .of_forall fun i => by
    have := abs_add_le (f i) (g i)
    simp only [abs_mul, abs_two]
    exact (le_total |g i| |f i|).imp (fun _ => by linarith) fun _ => by linarith

theorem Tame.add (h : I.Tame f) (k : I.Tame g) : I.Tame fun i => f i + g i :=
  (abs_add_cases f g).elim ((I.tame_const 2).mul h).mono ((I.tame_const 2).mul k).mono

theorem Tiny.add (h : I.Tiny f) (k : I.Tiny g) : I.Tiny fun i => f i + g i :=
  (abs_add_cases f g).elim ((I.tame_const 2).mul_tiny h).mono ((I.tame_const 2).mul_tiny k).mono

theorem Tame.neg (h : I.Tame f) : I.Tame fun i => -f i := h.mono (by simp)

theorem Tiny.tendsto (h : I.Tiny f) : Tendsto f I.𝒰 (nhds 0) :=
  let ⟨_, hc, h⟩ := h; squeeze_zero_norm' h ((tendsto_rpow_neg_atTop hc).comp I.tendsto)

theorem Tiny.tame (h : I.Tiny f) : I.Tame f :=
  (I.tame_const 1).mono <| h.tendsto.abs.eventually_le_const (by simp)

theorem lt_of_not_tiny (h : ¬I.Tiny f) {c : ℝ} (hc : 0 < c) : ∀ᶠ i in I.𝒰, I.U i ^ (-c) < |f i| := by
  simpa using Ultrafilter.eventually_not.2 fun k => h ⟨c, hc, k⟩

theorem tame_inv (h : ¬I.Tiny f) : I.Tame fun i => (f i)⁻¹ := fun c hc => by
  filter_upwards [lt_of_not_tiny h hc] with i k
  rw [Real.rpow_neg (I.U_pos i).le] at k
  exact (abs_inv _).trans_le (inv_le_of_inv_le₀ (Real.rpow_pos_of_pos (I.U_pos i) _) k.le)

variable (I : Index)

structure Numbers where
  K : Type
  [field : Field K]
  [order : LinearOrder K]
  [ordered : IsStrictOrderedRing K]
  st : (I → ℝ) → K
  add {f g : I → ℝ} : I.Tame f → I.Tame g → st (fun i => f i + g i) = st f + st g
  mul {f g : I → ℝ} : I.Tame f → I.Tame g → st (fun i => f i * g i) = st f * st g
  eq_zero {f : I → ℝ} : I.Tame f → (st f = 0 ↔ I.Tiny f)
  onto (a) : ∃ f, I.Tame f ∧ st f = a

private def ring : Subring (I → ℝ) where
  carrier := {f | I.Tame f}
  zero_mem' := I.tame_const 0
  one_mem' := I.tame_const 1
  add_mem' := Tame.add
  mul_mem' := Tame.mul
  neg_mem' := Tame.neg

private def ideal : Ideal (ring I) where
  carrier := {f | I.Tiny f.1}
  zero_mem' := I.tiny_zero
  add_mem' := Tiny.add
  smul_mem' a _ := Tame.mul_tiny a.2

private theorem isMaximal : (ideal I).IsMaximal := Ideal.isMaximal_iff.2
  ⟨fun h => one_ne_zero (tendsto_const_nhds_iff.1 (Tiny.tendsto (f := fun _ => 1) h)), fun J f le h k => by
    let g : ring I := ⟨_, tame_inv h⟩
    have : 1 - g * f ∈ J := le <| I.tiny_zero.mono <| (lt_of_not_tiny h one_pos).mono fun i a => by
      simp [g, abs_pos.1 ((Real.rpow_pos_of_pos (I.U_pos i) _).trans a)]
    simpa using J.add_mem this (J.mul_mem_left g k)⟩

private theorem numbers_of {K : Type} [Field K] (φ : ring I →+* K) (onto : Function.Surjective φ)
    (ker : ∀ f, φ f = 0 ↔ I.Tiny f.1) : Nonempty I.Numbers := by
  classical
  let C : RingCone K :=
    { carrier := {a | ∃ f : ring I, (∀ᶠ i in I.𝒰, 0 ≤ f.1 i) ∧ φ f = a}
      zero_mem' := ⟨0, by simp, map_zero φ⟩
      one_mem' := ⟨1, by simp, map_one φ⟩
      add_mem' := fun ⟨f, a, b⟩ ⟨g, c, d⟩ => ⟨f + g, (a.and c).mono fun _ h => add_nonneg h.1 h.2, by simp [b, d]⟩
      mul_mem' := fun ⟨f, a, b⟩ ⟨g, c, d⟩ => ⟨f * g, (a.and c).mono fun _ h => mul_nonneg h.1 h.2, by simp [b, d]⟩
      eq_zero_of_mem_of_neg_mem' := fun ⟨f, a, b⟩ ⟨g, c, d⟩ => b ▸ (ker f).2 (((ker (f + g)).1 (by simp [b, d])).mono
        ((a.and c).mono fun i h => abs_le_abs_of_nonneg h.1 (le_add_of_nonneg_right h.2))) }
  have : HasMemOrNegMem C := ⟨fun a => by
    obtain ⟨f, rfl⟩ := onto a
    exact (Ultrafilter.eventually_or.1 (.of_forall fun i => le_total 0 (f.1 i))).imp (⟨f, ·, rfl⟩)
      fun h => ⟨-f, by simpa using h, map_neg φ f⟩⟩
  let _ : LinearOrder K := .mkOfAddGroupCone C
  have : IsOrderedRing K := .mkOfCone C
  refine ⟨⟨K, fun f => if h : I.Tame f then φ ⟨f, h⟩ else 0, fun a b => ?_, fun a b => ?_, fun a => ?_, fun a => ?_⟩⟩
  · simp only [a, b, a.add b, dite_true, ← map_add]; rfl
  · simp only [a, b, a.mul b, dite_true, ← map_mul]; rfl
  · simp only [a, dite_true, ker]
  · obtain ⟨f, rfl⟩ := onto a
    exact ⟨f.1, f.2, by simp only [show I.Tame f.1 from f.2, dite_true]⟩

instance : Nonempty I.Numbers :=
  have := isMaximal I
  letI := Ideal.Quotient.field (ideal I)
  numbers_of I (Ideal.Quotient.mk (ideal I)) Ideal.Quotient.mk_surjective fun _ => Ideal.Quotient.eq_zero_iff_mem

opaque numbers : I.Numbers

def K : Type := I.numbers.K
instance : Field I.K := I.numbers.field
instance : LinearOrder I.K := I.numbers.order
instance : IsStrictOrderedRing I.K := I.numbers.ordered

def st (f : I → ℝ) : I.K := I.numbers.st f

structure IsTameRepresentative (f : I → ℝ) (a : I.K) : Prop where
  tame : I.Tame f
  eq : I.st f = a

variable {I} {f g : I → ℝ} {a b : I.K}

theorem Tame.is (h : I.Tame f) : I.IsTameRepresentative f (I.st f) := ⟨h, rfl⟩

theorem IsTameRepresentative.add (h : I.IsTameRepresentative f a) (k : I.IsTameRepresentative g b) : I.IsTameRepresentative (fun i => f i + g i) (a + b) :=
  ⟨h.1.add k.1, h.2 ▸ k.2 ▸ I.numbers.add h.1 k.1⟩

theorem IsTameRepresentative.mul (h : I.IsTameRepresentative f a) (k : I.IsTameRepresentative g b) : I.IsTameRepresentative (fun i => f i * g i) (a * b) :=
  ⟨h.1.mul k.1, h.2 ▸ k.2 ▸ I.numbers.mul h.1 k.1⟩

theorem is_zero_iff : I.IsTameRepresentative f 0 ↔ I.Tiny f :=
  ⟨fun h => (I.numbers.eq_zero h.1).1 h.2, fun h => ⟨h.tame, (I.numbers.eq_zero h.tame).2 h⟩⟩

theorem IsTameRepresentative.congr (s : I.IsTameRepresentative f a) (e : ∀ᶠ i in I.𝒰, f i = g i) : I.IsTameRepresentative g a := by
  have t : I.Tiny fun i => g i - f i := I.tiny_zero.mono (e.mono fun i h => by simp [h])
  simpa using s.add (is_zero_iff.2 t)

theorem IsTameRepresentative.unique (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) (e : ∀ᶠ i in I.𝒰, f i = g i) : a = b := (s.congr e).eq.symm.trans t.eq
theorem is_zero (I : Index) : I.IsTameRepresentative (fun _ => 0) 0 := is_zero_iff.2 I.tiny_zero

theorem is_one (I : Index) : I.IsTameRepresentative (fun _ => 1) 1 := by
  have s := (I.tame_const 1).is
  refine ⟨s.tame, mul_left_eq_self₀.1 ((s.mul s).unique s (by simp)) |>.resolve_right fun h => ?_⟩
  exact one_ne_zero (tendsto_const_nhds_iff.1 (is_zero_iff.1 (h ▸ s)).tendsto)

theorem is_natCast (I : Index) (n : ℕ) : I.IsTameRepresentative (fun _ => n) n := by
  induction n with
  | zero => simpa using I.is_zero
  | succ n h => simpa using h.add I.is_one

theorem is_ofNat (I : Index) (n : ℕ) [n.AtLeastTwo] : I.IsTameRepresentative (fun _ => ofNat(n)) ofNat(n) := I.is_natCast n

theorem IsTameRepresentative.neg (s : I.IsTameRepresentative f a) : I.IsTameRepresentative (fun i => -f i) (-a) :=
  ⟨s.tame.neg, eq_neg_of_add_eq_zero_right ((s.add s.tame.neg.is).unique I.is_zero (by simp))⟩

theorem IsTameRepresentative.sub (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) : I.IsTameRepresentative (fun i => f i - g i) (a - b) := by
  simpa only [sub_eq_add_neg] using s.add t.neg

theorem IsTameRepresentative.pow (s : I.IsTameRepresentative f a) (n : ℕ) : I.IsTameRepresentative (fun i => f i ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using I.is_one
  | succ n h => simpa only [pow_succ] using h.mul s

theorem is_sum {ι : Type*} (S : Finset ι) {f : ι → I → ℝ} {a : ι → I.K} (s : ∀ k ∈ S, I.IsTameRepresentative (f k) (a k)) :
    I.IsTameRepresentative (fun i => ∑ k ∈ S, f k i) (∑ k ∈ S, a k) := by
  induction S using Finset.cons_induction with
  | empty => simpa using I.is_zero
  | cons k S n h => simpa only [Finset.sum_cons] using (s k (by simp)).add (h fun k m => s k (by simp [m]))

theorem IsTameRepresentative.tiny_sub (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g a) : I.Tiny fun i => f i - g i := is_zero_iff.1 (sub_self a ▸ s.sub t)

theorem Tame.sqrt (s : I.Tame f) : I.Tame fun i => √(f i) :=
  ((I.tame_const 1).add (s.mul s)).mono <| .of_forall fun i => abs_le_abs_of_nonneg (Real.sqrt_nonneg _) <|
    Real.sqrt_le_iff.2 ⟨by nlinarith, by nlinarith [sq_nonneg (f i - 1), sq_nonneg (f i), sq_nonneg (f i * f i)]⟩

theorem IsTameRepresentative.le (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) (le : ∀ᶠ i in I.𝒰, f i ≤ g i) : a ≤ b := by
  have r := (t.sub s).tame.sqrt.is
  rw [← sub_nonneg, ← (r.mul r).unique (t.sub s) (le.mono fun i h => Real.mul_self_sqrt (sub_nonneg.2 h))]
  exact mul_self_nonneg _

theorem IsTameRepresentative.eventually_lt (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) (lt : a < b) : ∀ᶠ i in I.𝒰, f i < g i := by
  simpa using Ultrafilter.eventually_not.2 fun h => (t.le s h).not_gt lt

theorem IsTameRepresentative.eventually_pos (s : I.IsTameRepresentative f a) (h : 0 < a) : ∀ᶠ i in I.𝒰, 0 < f i := I.is_zero.eventually_lt s h

theorem IsTameRepresentative.inv (s : I.IsTameRepresentative f a) (h : a ≠ 0) : I.IsTameRepresentative (fun i => (f i)⁻¹) a⁻¹ := by
  have n : ¬I.Tiny f := fun t => h (s.eq.symm.trans (is_zero_iff.2 t).eq)
  exact ⟨tame_inv n, eq_inv_of_mul_eq_one_right <| (s.mul (tame_inv n).is).unique I.is_one <|
    (lt_of_not_tiny n one_pos).mono fun i k => mul_inv_cancel₀ (abs_pos.1 ((Real.rpow_pos_of_pos (I.U_pos i) _).trans k))⟩

theorem IsTameRepresentative.div (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) (h : b ≠ 0) : I.IsTameRepresentative (fun i => f i / g i) (a / b) := by
  simpa only [div_eq_mul_inv] using s.mul (t.inv h)

theorem Tiny.int_eq_zero {n : I → ℤ} (h : I.Tiny fun i => n i) : ∀ᶠ i in I.𝒰, n i = 0 :=
  (h.tendsto.abs.eventually_lt_const (u := 1) (by simp)).mono fun _ k => Int.abs_lt_one_iff.1 (by exact_mod_cast k)

section
open Polynomial Topology

private abbrev Pair (I : Index) := I.K × Germ (I.𝒰 : Filter I) ℝ

private def Good (S : Subring (Pair I)) : Prop := ∀ z ∈ S, (∃ f : I → ℝ, ↑f = z.2 ∧ I.IsTameRepresentative f z.1) ∧ (z.1 = 0 → z.2 = 0)

variable {S : Type} [CommRing S] {φ : S →+* I.K} {ψ : S →+* Germ (I.𝒰 : Filter I) ℝ}

private theorem exists_eval (h : ∀ z, ∃ f : I → ℝ, ↑f = ψ z ∧ I.IsTameRepresentative f (φ z)) (p : S[X]) :
    ∃ G : I → ℝ → ℝ, (∀ i, Continuous (G i)) ∧ ∀ {x : I → ℝ} {b}, I.IsTameRepresentative x b →
      ↑(fun i => G i (x i)) = p.eval₂ ψ x ∧ I.IsTameRepresentative (fun i => G i (x i)) (p.eval₂ φ b) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨G, c, e⟩ := hp
    obtain ⟨G', c', e'⟩ := hq
    refine ⟨G + G', fun i => (c i).add (c' i), fun s => ?_⟩
    rw [eval₂_add, eval₂_add, ← (e s).1, ← (e' s).1]
    exact ⟨rfl, (e s).2.add (e' s).2⟩
  | monomial n z =>
    obtain ⟨f, e, t⟩ := h z
    refine ⟨fun i x => f i * x ^ n, fun i => by fun_prop, fun s => ?_⟩
    rw [eval₂_monomial, eval₂_monomial, ← e]
    exact ⟨rfl, t.mul (s.pow n)⟩

private theorem hensel (h : ∀ z, ∃ f : I → ℝ, ↑f = ψ z ∧ I.IsTameRepresentative f (φ z)) {p : S[X]} (root : p.eval₂ φ a = 0)
    (simple : p.derivative.eval₂ φ a ≠ 0) : ∃ x, I.IsTameRepresentative x a ∧ p.eval₂ ψ x = 0 := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (show (p.map φ).IsRoot a by simpa [eval_map] using root)
  have e (b) : p.eval₂ φ b = (b - a) * q.eval b := by simp [← eval_map, hq]
  have ne : q.eval a ≠ 0 := by simpa [← eval_map, ← derivative_map, hq] using simple
  let _ := Preorder.topology I.K
  have : OrderTopology I.K := ⟨rfl⟩
  obtain ⟨l, r, -, m, near⟩ := exists_Icc_mem_subset_of_mem_nhds
    (((q.continuous.tendsto a).mul_const (q.eval a)).eventually_const_lt (mul_self_pos.2 ne))
  obtain ⟨la, ar⟩ := Icc_mem_nhds_iff.1 m
  have lr := la.trans ar
  have pl : 0 < q.eval l * q.eval a := near ⟨le_rfl, lr.le⟩
  have pr : 0 < q.eval r * q.eval a := near ⟨lr.le, le_rfl⟩
  have sign : p.eval₂ φ l * p.eval₂ φ r < 0 := by
    rw [e, e, mul_mul_mul_comm]
    refine mul_neg_of_neg_of_pos (by nlinarith) (pos_of_mul_pos_left ?_ (mul_self_nonneg (q.eval a)))
    linarith [mul_pos pl pr]
  obtain ⟨G, c, k⟩ := exists_eval h p
  obtain ⟨u, tu, rfl⟩ := I.numbers.onto l
  obtain ⟨v, tv, rfl⟩ := I.numbers.onto r
  obtain ⟨x, hx⟩ : ∃ x : I → ℝ, ∀ᶠ i in I.𝒰, x i ∈ Set.Icc (u i) (v i) ∧ G i (x i) = 0 := by
    refine Eventually.choice (r := fun i x => x ∈ Set.Icc (u i) (v i) ∧ G i x = 0) ?_
    filter_upwards [tu.is.eventually_lt tv.is lr, ((k tu.is).2.mul (k tv.is).2).eventually_lt I.is_zero sign] with i lt n
    rcases mul_neg_iff.1 n with n | n
    · exact intermediate_value_Icc' lt.le (c i).continuousOn ⟨n.2.le, n.1.le⟩
    · exact intermediate_value_Icc lt.le (c i).continuousOn ⟨n.1.le, n.2.le⟩
  have tx : I.Tame x := fun c hc => by
    filter_upwards [tu c hc, tv c hc, hx] with i a b m using (abs_le_max_abs_abs m.1.1 m.1.2).trans (max_le a b)
  have px : 0 < q.eval (I.st x) * q.eval a := near ⟨tu.is.le tx.is (hx.mono fun _ m => m.1.1),
    tx.is.le tv.is (hx.mono fun _ m => m.1.2)⟩
  have zero := (k tx.is).2.unique I.is_zero (hx.mono fun _ m => m.2)
  rw [e, mul_eq_zero, sub_eq_zero] at zero
  exact ⟨x, ⟨tx, zero.resolve_right (left_ne_zero_of_mul px.ne')⟩, (k tx.is).1 ▸ Germ.coe_eq.2 (hx.mono fun _ m => m.2)⟩

private theorem exists_lift (h : ∀ z, ∃ f : I → ℝ, ↑f = ψ z ∧ I.IsTameRepresentative f (φ z)) (inj : Function.Injective φ) (a : I.K) :
    ∃ x, I.IsTameRepresentative x a ∧ ∀ p : S[X], p.eval₂ φ a = 0 → p.eval₂ ψ x = 0 := by
  have := inj.isDomain
  have := φ.charZero
  by_cases! tr : ∀ p : S[X], p.eval₂ φ a = 0 → p = 0
  · obtain ⟨x, t, e⟩ := I.numbers.onto a
    exact ⟨x, ⟨t, e⟩, fun p k => by simp [tr p k]⟩
  obtain ⟨q, ⟨root, ne⟩, min⟩ := (degree_lt_wf (R := S)).has_min {p | p.eval₂ φ a = 0 ∧ p ≠ 0} tr
  obtain ⟨x, s, z⟩ := hensel h root fun k => min _ ⟨k, fun d => (natDegree_pos_of_eval₂_root ne φ root
    ((injective_iff_map_eq_zero φ).1 inj)).ne' (derivative_eq_zero.1 d)⟩ (degree_derivative_lt ne)
  have lead : ψ q.leadingCoeff ≠ 0 := fun k => by
    obtain ⟨f, e, t⟩ := h q.leadingCoeff
    exact leadingCoeff_ne_zero.2 ne (inj (by simpa using t.unique I.is_zero (Germ.coe_eq.1 (e.trans k))))
  refine ⟨x, s, fun p => ?_⟩
  induction p using (degree_lt_wf (R := S)).induction with | _ p ih
  intro k
  rcases eq_or_ne p 0 with rfl | np
  · simp
  have le : q.natDegree ≤ p.natDegree := natDegree_le_natDegree (not_lt.1 (min p ⟨k, np⟩))
  have d := degree_C_mul (p := p) (leadingCoeff_ne_zero.2 ne)
  have := ih (C q.leadingCoeff * p - C p.leadingCoeff * (X ^ (p.natDegree - q.natDegree) * q))
    ((degree_sub_lt_left (by
      rw [d, degree_C_mul (leadingCoeff_ne_zero.2 np), degree_mul, degree_X_pow, degree_eq_natDegree np,
        degree_eq_natDegree ne]
      norm_cast; omega) (by simp [ne, np]) (by simp [mul_comm])).trans_eq d) (by simp [k, root])
  simpa [z, lead] using this

private theorem exists_maximal (I : Index) : ∃ S : Subring (Pair I), Maximal Good S ∧
    ∀ a (n : I → ℤ), I.IsTameRepresentative (fun i => n i) a → (a, ↑fun i => (n i : ℝ)) ∈ S := by
  let S₀ : Subring (Pair I) :=
    { carrier := {z | ∃ n : I → ℤ, ↑(fun i => (n i : ℝ)) = z.2 ∧ I.IsTameRepresentative (fun i => n i) z.1}
      zero_mem' := ⟨0, by simp; rfl, by simpa using I.is_zero⟩
      one_mem' := ⟨1, by simp; rfl, by simpa using I.is_one⟩
      add_mem' := fun ⟨m, a, b⟩ ⟨n, c, d⟩ => ⟨m + n, by simp [← a, ← c]; rfl, by simpa using b.add d⟩
      mul_mem' := fun ⟨m, a, b⟩ ⟨n, c, d⟩ => ⟨m * n, by simp [← a, ← c]; rfl, by simpa using b.mul d⟩
      neg_mem' := fun ⟨m, a, b⟩ => ⟨-m, by simp [← a]; rfl, by simpa using b.neg⟩ }
  have good : Good S₀ := fun z ⟨n, e, s⟩ => ⟨⟨_, e, s⟩, fun h =>
    e ▸ Germ.coe_eq.2 ((is_zero_iff.1 (h ▸ s)).int_eq_zero.mono fun _ k => by simp [k])⟩
  obtain ⟨S, le, max⟩ := zorn_le_nonempty₀ {S | Good S} (fun c sub chain T m => ⟨sSup c, fun z k =>
    let ⟨_, a, b⟩ := (Subring.mem_sSup_of_directedOn ⟨T, m⟩ chain.directedOn).1 k; sub a z b, fun _ => le_sSup⟩) S₀ good
  exact ⟨S, max, fun a n s => le ⟨n, rfl, s⟩⟩

private theorem exists_mem {S : Subring (Pair I)} (max : Maximal Good S) (a : I.K) : ∃ x, (a, x) ∈ S := by
  let φ := (RingHom.fst _ _).comp S.subtype
  let ψ := (RingHom.snd _ _).comp S.subtype
  have h (z : S) : ∃ f : I → ℝ, ↑f = ψ z ∧ I.IsTameRepresentative f (φ z) := (max.1 z z.2).1
  obtain ⟨x, s, k⟩ := exists_lift h ((injective_iff_map_eq_zero φ).2 fun z e => Subtype.ext (Prod.ext e ((max.1 z z.2).2 e))) a
  refine ⟨x, max.2 (y := (eval₂RingHom S.subtype (a, ↑x)).range) ?_ (fun z m => ⟨C ⟨z, m⟩, by simp⟩) ⟨X, by simp⟩⟩
  rintro _ ⟨p, rfl⟩
  have e : (eval₂RingHom S.subtype (a, ↑x) p).1 = p.eval₂ φ a := hom_eval₂ p S.subtype (RingHom.fst I.K (Germ (I.𝒰 : Filter I) ℝ)) (a, ↑x)
  have e' : (eval₂RingHom S.subtype (a, ↑x) p).2 = p.eval₂ ψ x := hom_eval₂ p S.subtype (RingHom.snd I.K (Germ (I.𝒰 : Filter I) ℝ)) (a, ↑x)
  obtain ⟨G, -, t⟩ := exists_eval h p
  rw [e, e']
  exact ⟨⟨_, t s⟩, k p⟩

end

variable (I) in
theorem exists_section : ∃ s : I.K →+* Germ (I.𝒰 : Filter I) ℝ, (∀ a (f : I → ℝ), ↑f = s a → I.IsTameRepresentative f a) ∧
    ∀ a (n : I → ℕ), I.IsTameRepresentative (fun i => n i) a → s a = ↑fun i => (n i : ℝ) := by
  obtain ⟨S, max, nat⟩ := exists_maximal I
  choose s m using exists_mem max
  have e {a x} (h : (a, x) ∈ S) : s a = x := sub_eq_zero.1 ((max.1 _ (S.sub_mem (m a) h)).2 (sub_self a))
  refine ⟨⟨⟨⟨s, e S.one_mem⟩, fun a b => e (S.mul_mem (m a) (m b))⟩, e S.zero_mem, fun a b => e (S.add_mem (m a) (m b))⟩,
    fun a f h => ?_, fun a n h => e (by simpa using nat a (fun i => n i) (by simpa using h))⟩
  obtain ⟨g, k, t⟩ := (max.1 _ (m a)).1
  exact t.congr (Germ.coe_eq.1 (k.trans h.symm))

def K.out (a : I.K) : I → ℝ := Quotient.out (I.exists_section.choose a)

theorem K.is_out (a : I.K) : I.IsTameRepresentative a.out a := I.exists_section.choose_spec.1 a _ (Quotient.out_eq _)

def K.log (a : I.K) : I.K := I.st fun i => Real.log (a.out i)

variable (I)

def logU : I.K := I.st fun i => Real.log (I.U i)

end Index
end FiniteCoverTheory.DivisibilityMarkings
