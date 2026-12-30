import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Support

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Filter Support
open FormsAsCovers.Tests.Sheaves hiding Null
open MvPolynomial (X)
variable {P : Type} {n : ℕ} {u v a H : P → ℝ} {l m : Multiset (P → ℝ)} {ζ : Tests.Poly P} {S : Support P n}

theorem op_eq_zero {T : Sheaves P} {M c χ} (t : T.IsTest (fun _ => True) c χ) (a : u ∈ T.Nef) (b : v ∈ T.Nef) (e : T.twist (u + v) M = M) :
    T.op (X u) χ M = 0 := by
  have d := mem_div a
  have ds := add_mem d (mem_div b)
  have e (k : ℕ) : T.twist (k • (u + v)) M = M := by
    induction k with
    | zero => simpa using T.twist_zero M
    | succ k h => rw [succ_nsmul, T.twist_add (nsmul_mem ds k) ds, e, h]
  have le (k : ℕ) : T.mass (T.twist (k • -u) M) ≤ T.cost 1 * T.mass M := by
    have := T.twist_add (nsmul_mem (neg_mem d) k) (nsmul_mem ds k) M
    rw [e, ← smul_add, neg_add_cancel_left] at this
    rw [← this]
    exact T.mass_twist le_rfl (by simpa only [one_smul] using add_mem T.nef (nsmul_mem b k))
      (by simpa only [one_smul, smul_neg, sub_neg_eq_add] using add_mem T.nef (nsmul_mem a k)) this
  let f (j k : ℕ) := T.act ((1 - T.shift (-u)) ^ j * T.todd u) χ (T.twist (k • -u) M)
  have step (j k) : f (j + 1) k = f j k - f j (k + 1) := by
    simp only [f]
    rw [pow_succ', mul_assoc, map_mul, succ_nsmul', T.twist_add (neg_mem d) (nsmul_mem (neg_mem d) k), Module.End.mul_apply, map_sub, map_one]
    exact congrArg (_ - ·) (act_shift (neg_mem d))
  have down (j) (z : ∀ k, f (j + 1) k = 0) : f 1 0 = 0 := by
    induction j with
    | zero => exact z 0
    | succ j ih =>
      have lin (k : ℕ) : f (j + 1) k = f (j + 1) 0 ∧ k * f (j + 1) 0 = f j 0 - f j k := by
        induction k with
        | zero => simp
        | succ k h => push_cast; constructor <;> linarith [z k, step (j + 1) k, step j k, h.1, h.2]
      obtain ⟨c, t⟩ := thick_top.exists_act t ((1 - T.shift (-u)) ^ j * T.todd u)
      refine ih fun k => (lin k).1.trans (eq_zero_of_bounded (b := |f j 0| + c * (T.cost 1 * T.mass M)) fun k => ?_)
      exact (lin k).2 ▸ (abs_sub ..).trans (add_le_add_right ((t.le trivial).trans (mul_le_mul_of_nonneg_left (le k) t.nonneg)) _)
  simpa only [f, zero_smul, T.twist_zero, pow_one, op_X, log] using down (2 * T.C) fun k =>
    thick_top.act_triv (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_pow_mem _ (pow_mem_triv _) (Nat.le_succ _))) t.1 trivial

variable [Divisors P]

open Classical in
def Support.rep (S : Support P n) (u : P → ℝ) : P → ℝ := if h : S.IsDiv u then (isDiv_iff.1 h).choose⁺ else 0

theorem Support.rep_spec (S : Support P n) (u) : IsDivisor (S.rep u) ∧ 0 ≤ S.rep u := by
  unfold rep; split_ifs with h; exacts [⟨(isDiv_iff.1 h).choose_spec.1.max .zero, le_sup_right⟩, ⟨.zero, le_rfl⟩]

theorem Support.areEffectiveDivisors_map_rep (S : Support P n) (l : Multiset (P → ℝ)) : AreEffectiveDivisors (l.map S.rep) := Multiset.forall_mem_map_iff.2 fun u _ => S.rep_spec u

theorem Support.IsDiv.rep (h : S.IsDiv u) (q : 0 ≤ u) : Small S.chain (S.rep u - u) := (isDiv_iff.1 h).choose_spec.2.of_le fun p => by
  have : 0 ≤ u p := q p
  simp only [Support.rep, h, ↓reduceDIte, Pi.sub_apply, posPart, Pi.sup_apply, Pi.zero_apply]; grind

theorem Support.Eff.close (h : S.Eff l) : S.Close (l.map S.rep) l := fun u m => ⟨_, Multiset.mem_map_of_mem _ m, (h u m).1.rep (h u m).2⟩

def Support.signed (S : Support P n) (u : P → ℝ) : P → ℝ := S.rep u⁺ - S.rep u⁻

theorem Support.isDivisor_signed (S : Support P n) (u) : IsDivisor (S.signed u) := (S.rep_spec _).1.sub (S.rep_spec _).1

theorem Support.IsDiv.signed (h : S.IsDiv u) : Small S.chain (S.signed u - u) := by
  convert (IsDiv.rep (u := u⁺) (h.sup .zero) le_sup_right).sub (IsDiv.rep (u := u⁻) (h.neg.sup .zero) le_sup_right) using 1
  rw [Support.signed]; linear_combination posPart_sub_negPart u

namespace Family
variable {ι : Type*} {F : Filter ι} (A : Family S F)

def value (ζ : Tests.Poly P) (l : Multiset (P → ℝ)) (i : ι) : ℝ := (A.sheaf i).deg (A.χ i) ζ l

theorem value_le (c : a ∈ S.cells) (k : ℕ) (R H) : ∃ C, A.sizes.Bounds C ∧ ∀ l m, (l + m).card ≤ k → (∀ u ∈ l, 0 ≤ u) → S.Within a R l →
    (∀ u ∈ l + m, S.Dom H u) → ∀ᶠ i in F, |A.value ((m.map S.signed).map X).prod (l.map S.rep) i| ≤ C i := by
  obtain ⟨K, cK, b, up⟩ : ∃ K, IsConvex K ∧ S.Dom K S.band ∧ ∀ u v, S.Dom H u → Small S.chain (v - u) → S.Dom K v := by
    obtain ⟨K, d⟩ := A.band
    have b : S.Dom K S.band := .of_dominates d (by simpa using .zero)
    by_cases! h : ¬S.Convex H
    · exact ⟨K, d.convex, b, fun _ _ d => (h d.convex).elim⟩
    obtain ⟨G, g, s⟩ := h
    refine ⟨K + G, d.convex.add g, b.add_convex (.of_convex g), fun u v h t => ?_⟩
    replace h := h.add_convex (.of_convex d.convex)
    exact ⟨h.1.of_small ((t.sub s).congr fun _ => by simp; ring), h.2.of_small ((t.neg.sub s).congr fun _ => by simp; ring)⟩
  obtain ⟨N, dp⟩ := A.exists_eventually_dies c k
  obtain ⟨C, const⟩ := A.const
  choose g le using fun r : ℕ => exists_deg_le P C k (N * ⌈R⌉₊) (a := (2 * r) ^ C) (by positivity)
  refine ⟨fun i => g (sizeIn (A.T i) K), ⟨_, ⟨K, cK, rfl⟩, (|g ·|), .of_forall fun _ => le_rfl⟩, fun l m card q w d => ?_⟩
  have e : S.Eff l := fun u x => ⟨(d u (by simp [x])).isDiv, q u x⟩
  have all : ∀ u ∈ S.band ::ₘ (l.map S.rep + m.map S.signed), IsDivisor u ∧ S.Dom K u := by
    simp only [Multiset.mem_cons, Multiset.mem_add, or_imp, forall_and (p := fun u => u ∈ l → _)] at d ⊢
    refine fun v => ⟨(· ▸ ⟨A.band, b⟩), fun y => ?_, fun y => ?_⟩ <;> obtain ⟨u, x, rfl⟩ := Multiset.mem_map.1 y
    exacts [⟨(S.rep_spec u).1, up _ _ (d.1 u x) ((e u x).1.rep (q u x))⟩, ⟨S.isDivisor_signed u, up _ _ (d.2 u x) (d.2 u x).isDiv.signed⟩]
  filter_upwards [dp (S.areEffectiveDivisors_map_rep l) (by simp at card ⊢; omega) (e.close.within w) (Nat.le_succ _), const, A.eff A.band S.band_nonneg,
    (eventually_all_finite (Multiset.finite_toSet _)).2 fun u x => A.eventually_twistMassLeCost cK (all u x).1 (all u x).2] with i dp const eff cost
  exact le _ _ const eff (A.test i) (A.mass i) dp (by simpa using card) (const ▸ cost)

theorem bounds (e : S.Eff l) : S.Vertical l → A.sizes.Bounds (A.value 1 (l.map S.rep)) := fun ⟨_, c, R, w⟩ =>
  have ⟨H, _, d⟩ := Boundary.exists_dom (e · · |>.1)
  have ⟨_, ⟨r, m, g, b⟩, le⟩ := A.value_le c l.card R H
  ⟨r, m, g, (b.and (le l 0 (by simp) (e · · |>.2) w (by simpa))).mono fun _ h => h.2.trans (le_of_abs_le h.1)⟩

theorem value_null (e : AreEffectiveDivisors l) (z : S.Null l) : A.value ζ l =ᶠ[F] 0 :=
  (A.mass_zero e z).mono fun i => (thick_top.additive_act (A.test i).1 _).zero trivial

theorem value_add (a : AreEffectiveDivisors (u ::ₘ l)) (b : AreEffectiveDivisors (v ::ₘ l)) (x : S.Vertical (u ::ₘ l)) (y : S.Vertical (v ::ₘ l)) :
    A.value 1 ((u + v) ::ₘ l) =ᶠ[F] A.value 1 (u ::ₘ l) + A.value 1 (v ::ₘ l) := by
  filter_upwards [(A.eventually_isKilledBy a x).choose_spec, (A.eventually_isKilledBy b y).choose_spec] with i a b
  simpa [value, Cones.deg] using thick_top.todd_add (thick_top.additive_act (A.test i).1 (l.map (A.T i).todd).prod) (((A.sheaf i).eff a).2 u (by simp)).1
    (((A.sheaf i).eff b).2 v (by simp)).1 trivial trivial ((A.sheaf i).add a b) (add_comm v u ▸ (A.sheaf i).add b a)

theorem value_congr (a : AreEffectiveDivisors (u ::ₘ l)) (b : AreEffectiveDivisors (v ::ₘ l)) (x : S.Vertical (u ::ₘ l)) (s : Small S.chain (v - u)) :
    A.value 1 (u ::ₘ l) =ᶠ[F] A.value 1 (v ::ₘ l) := by
  have {u v} (a : AreEffectiveDivisors (u ::ₘ l)) (b : AreEffectiveDivisors (v ::ₘ l)) (x : S.Vertical (u ::ₘ l)) (s : Small S.chain (v - u)) :
      A.value 1 ((v ⊔ u) ::ₘ l) =ᶠ[F] A.value 1 (u ::ₘ l) := by
    have e : AreEffectiveDivisors ((v - u)⁺ ::ₘ l) := .cons (Multiset.forall_mem_cons.1 a).2 (((b v (by simp)).1.sub (a u (by simp)).1).max .zero) le_sup_right
    have z := isLower_null (null_of_small s (Multiset.mem_cons_self _ l)) (Under.rfl.pos _)
    rw [sup_eq_add_posPart_sub]
    filter_upwards [A.value_add a e x z.vertical, A.value_null (ζ := 1) e z] with i p q using by simp [p, q]
  exact (this a b x s).symm.trans (sup_comm u v ▸ this b a ((Close.rfl.cons s).vertical x) (by simpa using s.neg))

theorem value_sub (a : AreEffectiveDivisors (u ::ₘ l)) (b : AreEffectiveDivisors (v ::ₘ l)) (x : S.Vertical l) :
    A.value ζ (u ::ₘ l) - A.value ζ (v ::ₘ l) =ᶠ[F] A.value (X (u - v) * ζ) l := by
  rw [AreEffectiveDivisors, Multiset.forall_mem_cons] at a b
  filter_upwards [(A.eventually_isKilledBy a.2 x).choose_spec, A.eff a.1.1 a.1.2, A.eff b.1.1 b.1.2] with i dp a b
  let t := (A.T i).act (MvPolynomial.aeval (A.T i).log ζ * (l.map (A.T i).todd).prod) (A.χ i)
  have add : (A.T i).Additive (fun _ => True) t := thick_top.additive_act (A.test i).1 _
  have {w} (e : (A.T i).Eff w) : A.value ζ (w ::ₘ l) i = (A.T i).op (X w) t ((A.sheaf i).obj l) := by
    rw [← thick_top.res_eq_op e add trivial, value, Cones.deg, (A.sheaf i).cone dp e, Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul]; rfl
  nth_rw 1 [Pi.sub_apply, this a, this b, ← sub_add_cancel u v, thick_top.op_X_add add trivial (sub_mem a.1 b.1) b.1, add_sub_cancel_right, op_X,
    value, Cones.deg, map_mul _ (X _), mul_assoc, map_mul, MvPolynomial.aeval_X]; rfl

theorem expand_value (e : S.Eff l) (v : S.Vertical l) (d : ∀ u ∈ m, S.IsDiv u) :
    (expand m fun x => (A.value ζ ((l + x).map S.rep) : Germ F ℝ)) = A.value (((m.map S.signed).map X).prod * ζ) (l.map S.rep) := by
  induction m using Multiset.induction generalizing ζ with
  | empty => simp
  | cons u m ih =>
    obtain ⟨-, d⟩ := Multiset.forall_mem_cons.1 d
    rw [expand_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_left_comm, ← ih d]
    simp only [Multiset.add_cons, Multiset.map_cons]
    exact expand_congr d fun x ex _ => Germ.coe_eq.2 (A.value_sub ((S.areEffectiveDivisors_map_rep _).cons (S.rep_spec _).1 (S.rep_spec _).2)
      ((S.areEffectiveDivisors_map_rep _).cons (S.rep_spec _).1 (S.rep_spec _).2) ((e.add ex).close.vertical (isLower_vertical v (.of_subset fun _ => by simp +contextual))))

variable [CountableInterFilter F]

theorem isPositive : IsPositive S fun l => A.sizes.germ (A.value 1 (l.map S.rep)) where
  add {u v l} a b x y := Subtype.ext <| by
    have ⟨p, e⟩ := Multiset.forall_mem_cons.1 a
    have q := b v (by simp)
    have c := Eff.cons e (p.1.add q.1) (add_nonneg p.2 q.2)
    rw [Submodule.coe_add, (A.bounds a x).coe_germ, (A.bounds b y).coe_germ, (A.bounds c (x.add y)).coe_germ]
    have h (u) := (S.areEffectiveDivisors_map_rep l).cons (S.rep_spec u).1 (S.rep_spec u).2
    have z := c.close.vertical (x.add y)
    have x := a.close.vertical x
    have y := b.close.vertical y
    simp only [Multiset.map_cons] at x y z ⊢
    exact Germ.coe_eq.2 ((A.value_congr (v := S.rep u + S.rep v) (h _) ((S.areEffectiveDivisors_map_rep l).cons ((S.rep_spec u).1.add (S.rep_spec v).1) (add_nonneg (S.rep_spec u).2 (S.rep_spec v).2)) z
      ((((p.1.rep p.2).add (q.1.rep q.2)).sub ((p.1.add q.1).rep (add_nonneg p.2 q.2))).congr fun _ => by simp; ring)).trans (A.value_add (h u) (h v) x y))
  null {l} e z := Subtype.ext ((A.bounds e z.vertical).coe_germ.trans (Germ.coe_eq.2 (A.value_null (S.areEffectiveDivisors_map_rep l) (e.close.null z))))
  flat {u v l} e x cu cv z := Subtype.ext <| by
    have d : S.IsDiv u := .of_divisor cu.isDivisor
    have y {w l} (x : S.Vertical l) := isLower_vertical x (.of_subset (Multiset.subset_cons l w))
    rw [(A.bounds (e.pos d) (y x)).coe_germ, (A.bounds (e.neg d) (y x)).coe_germ, Germ.coe_eq]
    replace x := e.close.vertical x
    have h {w : P → ℝ} (d : IsDivisor w) : AreEffectiveDivisors (w⁺ ::ₘ l.map S.rep) := (S.areEffectiveDivisors_map_rep l).cons (d.max .zero) le_sup_right
    have eq {w} (d : IsDivisor w) := A.value_congr (h d) ((S.areEffectiveDivisors_map_rep l).cons (S.rep_spec w⁺).1 (S.rep_spec _).2) (y x) (IsDiv.rep (.of_divisor (d.max .zero)) le_sup_right)
    filter_upwards [eq cu.isDivisor, eq (w := -u) cu.isDivisor.neg, A.value_sub (ζ := 1) (h cu.isDivisor) (h (w := -u) cu.isDivisor.neg) x, A.nef cu, A.nef cv,
      A.twist_null (u := u + v) (S.areEffectiveDivisors_map_rep l) x (cu.add cv).isDivisor ((e.close.cons (by simpa using .zero)).null z)] with i p q eq a b z
    rw [Multiset.map_cons, Multiset.map_cons, ← p, ← posPart_neg, ← q]
    refine sub_eq_zero.1 (eq.trans ?_)
    simpa [value, Cones.deg, op_X] using op_eq_zero (thick_top.exists_act (A.test i) ((l.map S.rep).map (A.T i).todd).prod).choose_spec a b z
  bound {a} c k R H := by
    obtain ⟨C, b, le⟩ := A.value_le c k R H
    refine ⟨⟨C, C, b, rfl⟩, fun l m card q w d => ?_⟩
    have e : S.Eff l := fun u x => ⟨(d u (by simp [x])).isDiv, q u x⟩
    have dm (u) (x : u ∈ m) := (d u (by simp [x])).isDiv
    have v : S.Vertical l := ⟨a, c, R, w⟩
    have := ((map_expand A.sizes.germs.subtype.toAddMonoidHom).trans (expand_congr dm fun x ex _ =>
      (A.bounds (e.add ex) (isLower_vertical v (.of_subset fun _ => by simp +contextual))).coe_germ)).trans (A.expand_value e v dm)
    refine (congrArg (fun x : Germ F ℝ => x ⊔ -x) this).trans_le ?_
    rw [mul_one]; exact le l m card q w d

def degree : Degree S A.sizes.germs := A.isPositive.degree

theorem degree_eq (h : AreEffectiveDivisors l) (v : S.Vertical l) : (A.degree.deg l).1 = A.value 1 l := by
  have e : S.Eff l := fun u m => (h u m).imp_left .of_divisor
  have := A.isPositive.expand_eff (k := 0) (m := 0) e (by simp) (by simp [Support.Eff])
  simp only [zero_add, add_zero, expand_zero] at this
  refine (congrArg _ this).trans ((A.bounds e v).coe_germ.trans (Germ.coe_eq.2 ?_))
  suffices ∀ m, AreEffectiveDivisors m → S.Vertical (l + m) → A.value 1 (l + m) =ᶠ[F] A.value 1 (l.map S.rep + m) by simpa using (this 0 (by simp [AreEffectiveDivisors]) (by simpa)).symm
  clear this e v
  induction l using Multiset.induction with
  | empty => exact fun _ _ _ => .rfl
  | cons u l ih =>
    intro m k v
    obtain ⟨a, h⟩ := Multiset.forall_mem_cons.1 h
    have s := (IsDiv.of_divisor (S := S) a.1).rep a.2
    have b : AreEffectiveDivisors (l + m) := fun u e => (Multiset.mem_add.1 e).elim (h u) (k u)
    have := ih h _ (k.cons (S.rep_spec u).1 (S.rep_spec u).2)
    simp only [Multiset.cons_add, Multiset.add_cons, Multiset.map_cons] at this v ⊢
    exact (A.value_congr (b.cons a.1 a.2) (b.cons (S.rep_spec u).1 (S.rep_spec u).2) v s).trans (this ((Close.rfl.cons s).vertical v))

end Family
end FormsAsCovers.Boundary
