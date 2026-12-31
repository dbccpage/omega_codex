import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.ThetaDegree
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Support Half Finset
variable {n j : ℕ} {P Λ : Type} [Divisors P] [PseudoMetricSpace Λ] {E : Type*} [Values E] {S : Support P n} (I : Degree S E) {k : ℕ}
  (π : Patch (allPlaces P) k Λ) {u v g e : P → ℝ} {l m : Multiset (P → ℝ)}

theorem mem_div : u ∈ (allPlaces P).Div ↔ IsDivisor u :=
  ⟨fun h => have ⟨_, a, b⟩ := mem_span_cone.1 h; ((IsConvex.isDivisor b).sub (IsConvex.isDivisor a)).congr (by simp), fun ⟨H, d⟩ => Space.Dominates.div (H := H) ⟨d.1, d.2⟩⟩

theorem isDiv (h : u ∈ (allPlaces P).Div) : S.IsDiv u := .of_divisor (mem_div.1 h)

omit [Divisors P] in
theorem small_mul {B} (b : ∀ p, |g p| ≤ B) (s : Small S.chain u) : Small S.chain (g * u) :=
  (s.smul B).of_le fun p => by simpa using mul_le_mul_of_nonneg_right ((b p).trans (le_abs_self B)) (abs_nonneg (u p))

theorem proper_small (h : S.Proper (u ::ₘ l)) (s : Small S.chain (v - u)) : S.Proper (v ::ₘ l) :=
  have ⟨d, k⟩ := Multiset.forall_mem_cons.1 h.1
  ⟨Multiset.forall_mem_cons.2 ⟨by simpa using d.add (.of_small s), k⟩, (Close.rfl.cons s).vertical h.2⟩

theorem deg_small (h : S.Proper (u ::ₘ l)) (s : Small S.chain (v - u)) : I.deg (v ::ₘ l) = I.deg (u ::ₘ l) :=
  deg_congr I h ((proper_small h s).1 v (by simp)) (null_of_small s (by simp))

theorem deg_parts (h : S.Proper (u ::ₘ l)) : I.deg (u ::ₘ l) = I.deg (u⁺ ::ₘ l) - I.deg (u⁻ ::ₘ l) := by
  rw [sub_eq_iff_eq_add.1 (posPart_sub_negPart u), I.add h, add_sub_cancel_right]
  exact proper_of_le h ((h.1 u (by simp)).neg.sup .zero) 1 fun p => by change |max (-u p) 0| ≤ _; grind

def labelled : Set (P → ℝ) := {g | (∃ B, ∀ p, |g p| ≤ B) ∧ ∃ w : Weight Λ, ∀ p, 0 < π.e p → g p = w (π.label p)}

theorem isWeights : IsWeights (labelled π) where
  const r := ⟨⟨_, fun _ => le_rfl⟩, .const r, by simp⟩
  add := fun ⟨⟨_, a⟩, w, x⟩ ⟨⟨_, b⟩, v, y⟩ => ⟨⟨_, fun p => (abs_add_le ..).trans (add_le_add (a p) (b p))⟩, w + v, by simp +contextual [x, y]⟩
  mul := fun ⟨⟨_, a⟩, w, x⟩ ⟨⟨_, b⟩, v, y⟩ => ⟨⟨_, fun p => norm_mul_le_of_le (α := ℝ) (a p) (b p)⟩, w * v, by simp +contextual [x, y]⟩
  sup := fun ⟨⟨_, a⟩, w, x⟩ ⟨⟨_, b⟩, v, y⟩ =>
    ⟨⟨_, fun p => abs_max_le_max_abs_abs.trans (max_le_max (a p) (b p))⟩, .mk _ (w.lipschitz.max v.lipschitz), by simp +contextual [x, y]⟩
  bounded h := h.1

theorem below_zero : Below u π.e → ∀ {p}, ¬0 < π.e p → u p = 0
  | ⟨_, c, b⟩, p, h => abs_nonpos_iff.1 ((b p).trans (mul_nonpos_of_nonneg_of_nonpos c (not_lt.1 h)))

def ofWeight (w : Weight Λ) (p : P) : ℝ := if 0 < π.e p then w (π.label p) else 0

theorem ofWeight_mem (w) : ofWeight π w ∈ labelled π := by
  obtain ⟨K, c, m⟩ := π.isLabel.compact
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn w.continuous.continuousOn
  refine ⟨⟨|B|, fun p => ?_⟩, w, by simp +contextual [ofWeight]⟩
  unfold ofWeight; split_ifs with h; exacts [(b _ (m p h)).trans (le_abs_self B), by simp]

theorem weigh_eq (w) (b : Below u π.e) : weigh π.label w u = ofWeight π w * u := funext fun p => by
  by_cases h : 0 < π.e p <;> simp [weigh, ofWeight, h, below_zero π b]

variable (S) in
structure IsBoundedDivisor (u : P → ℝ) : Prop where
  div : S.IsDiv u
  below : Below u π.e

variable {π}

theorem weighs (b : Below u π.e) : Half.Weighs S (labelled π) u := fun v d o le => by
  have ⟨c, q, l⟩ := b
  have o' : 0 ≤ S.rep v ⊓ c • π.e := le_inf (S.rep_spec v).2 (smul_nonneg q π.isLabel.nonneg)
  have b' : Below (S.rep v ⊓ c • π.e) π.e := ⟨c, q, fun p => (abs_of_nonneg (o' p)).trans_le inf_le_right⟩
  obtain ⟨H, h⟩ := π.isLabel.weighs (mem_div.2 ((S.rep_spec v).1.min ((mem_div.1 π.isLabel.div).const_mul c))) b'
  refine ⟨H, fun ω ⟨_, w, e⟩ one => ?_⟩
  have s : Small S.chain (v - S.rep v ⊓ c • π.e) := (d.rep o).of_le fun p => by
    have := (le p).trans (le_of_abs_le (l p))
    simp only [Pi.sub_apply, Pi.inf_apply, Pi.smul_apply, smul_eq_mul]; grind
  have x := h w.clip w.abs_clip_apply_le_one
  rw [show weigh π.label w.clip (fun p => min (S.rep v p) (c * π.e p)) = ω * (S.rep v ⊓ c • π.e) from funext fun p => by
    by_cases z : 0 < π.e p
    · simp [weigh, Weight.clip_apply, ← e p z, abs_le.1 (one p)]
    · exact (mul_eq_zero_of_right _ (below_zero π b' z)).trans (mul_eq_zero_of_right _ (below_zero π b' z)).symm] at x
  exact ⟨⟨_, x.1, (small_mul one s).congr fun _ => by simp; ring⟩, _, x.2, (small_mul one s).neg.congr fun _ => by simp; ring⟩

namespace IsBoundedDivisor

theorem of_le (d : u ∈ (allPlaces P).Div) (o : 0 ≤ u) (le : u ≤ π.e) : IsBoundedDivisor S π u := ⟨isDiv d, .of_le o le⟩

theorem add : IsBoundedDivisor S π u → IsBoundedDivisor S π v → IsBoundedDivisor S π (u + v)
  | ⟨a, c, _, x⟩, ⟨b, d, _, y⟩ => ⟨a.add b, c + d, by positivity, fun p => (abs_add_le ..).trans (by linarith [x p, y p])⟩

theorem neg (h : IsBoundedDivisor S π u) : IsBoundedDivisor S π (-u) := ⟨h.1.neg, by simpa [Below] using h.2⟩

theorem pos : IsBoundedDivisor S π u → IsBoundedDivisor S π u⁺ | ⟨a, c, q, x⟩ => ⟨a.sup .zero, c, q, fun p => le_trans (by change |max (u p) 0| ≤ _; grind) (x p)⟩

theorem mul (h : IsBoundedDivisor S π u) (w : g ∈ labelled π) : IsBoundedDivisor S π (g * u) := by
  have d {u} (h : IsBoundedDivisor S π u) := (weighs h.pos.2).isDiv (isWeights π) h.pos.1 (posPart_nonneg u) w
  have ⟨c, _, x⟩ := h.2
  have ⟨B, b⟩ := w.1
  exact ⟨by simpa [← mul_sub] using (d h).sub (d h.neg), |B| * c, by positivity, fun p => by
    rw [mul_assoc]; exact norm_mul_le_of_le (α := ℝ) ((b p).trans (le_abs_self B)) (x p)⟩

theorem proper (h : IsBoundedDivisor S π u) (V : S.Proper {π.e}) (d : ∀ v ∈ l, S.IsDiv v) : S.Proper (u ::ₘ l) := by
  obtain ⟨c, q, b⟩ := h.2
  simpa using proper_insert (proper_of_le (l := 0) V h.1 c fun p => (b p).trans (by gcongr; exact le_abs_self _)) d

end IsBoundedDivisor

theorem on_e : IsBoundedDivisor S π π.e := .of_le π.isLabel.div π.isLabel.nonneg le_rfl
theorem on_a (i) : IsBoundedDivisor S π (π.a i) := .of_le (π.left.div i) (π.left.nonneg i) (π.left.le i)
theorem on_b (i) : IsBoundedDivisor S π (π.b i) := .of_le (π.right.div i) (π.right.nonneg i) (π.right.le i)

variable (π) in
def monomial (x : Fin k × Fin k) (p q : ℕ) : Multiset (P → ℝ) := .replicate p (π.a x.1) + .replicate q (π.b x.2)

theorem on_monomial {x p q} : ∀ v ∈ monomial π x p q, IsBoundedDivisor S π v ∧ 0 ≤ v := fun v m => by
  obtain m | m := Multiset.mem_add.1 m <;> rw [Multiset.eq_of_mem_replicate m]
  exacts [⟨on_a _, π.left.nonneg _⟩, ⟨on_b _, π.right.nonneg _⟩]

theorem div_monomial {x p q} : ∀ v ∈ monomial π x p q, S.IsDiv v := fun v m => (on_monomial v m).1.1

variable (π) in
def theta (u : P → ℝ) (x : Fin k × Fin k) : E := ∑ p ∈ range k, (-1 : ℝ) ^ (k - 1 - p) • I.deg (u ::ₘ monomial π x p (k - 1 - p))

variable (π) in
theorem exists_split : ∃ G : Fin k × Fin k → P → ℝ, (∀ x, G x ∈ (allPlaces P).Div ∧ 0 ≤ G x ∧ G x ≤ π.e ⊓ π.piece x.1 x.2) ∧ ∑ x, G x = π.e := by
  have o (x : Fin k × Fin k) : 0 ≤ π.piece x.1 x.2 := sub_nonneg.2 (sup_le (π.left.le _) (π.right.le _))
  refine Space.exists_parts univ (fun x => mem_div.2 ((mem_div.1 π.isLabel.div).sub ((mem_div.1 (π.left.div x.1)).max (mem_div.1 (π.right.div x.2)))))
    o π.isLabel.div π.isLabel.nonneg fun p => ?_
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (π.left.zero p) (π.right.zero p)
  exact le_trans (by simp [Patch.piece, x, y]) (single_le_sum (fun x _ => o x) (mem_univ (a, b)) p)

variable (π) in
def part : Fin k × Fin k → P → ℝ := (exists_split π).choose

theorem part_nonneg (x) : 0 ≤ part π x := ((exists_split π).choose_spec.1 x).2.1
theorem part_le (x) : part π x ≤ π.e ⊓ π.piece x.1 x.2 := ((exists_split π).choose_spec.1 x).2.2
theorem on_part (x) : IsBoundedDivisor S π (part π x) := .of_le ((exists_split π).choose_spec.1 x).1 (part_nonneg x) ((part_le x).trans inf_le_left)
theorem sum_part : ∑ x, part π x = π.e := (exists_split π).choose_spec.2

variable (π) in
def cycle (g : P → ℝ) : E := ∑ x, theta I π (g * part π x) x

variable (S π) in
def tame : Submodule ℝ (P → ℝ) where
  carrier := {g | ∀ x, IsBoundedDivisor S π (g * part π x)}
  zero_mem' x := (on_part x).mul ((isWeights π).const 0)
  add_mem' a b x := by rw [add_mul]; exact (a x).add (b x)
  smul_mem' r _ a x := by rw [smul_mul_assoc]; exact (a x).mul ((isWeights π).const r)

theorem tame_mul (w : g ∈ labelled π) (h : u ∈ tame S π) : g * u ∈ tame S π := fun x => by rw [mul_assoc]; exact (h x).mul w

theorem tame_indicator {C : Set P} (h : S.IsDiv (C.indicator 1 * π.e)) : C.indicator 1 ∈ tame S π := fun x => by
  have le (p) := (part_le (π := π) x p).trans inf_le_left
  have o (p) : 0 ≤ part π x p := part_nonneg x p
  refine ⟨?_, 1, zero_le_one, fun p => ?_⟩
  · convert h.inf (on_part (π := π) x).1 using 1
    ext p; by_cases m : p ∈ C <;> simp [m, le, o]
  · by_cases m : p ∈ C <;> simp [m, le, abs_of_nonneg (o p), (o p).trans (le p)]

variable (V : S.Proper {π.e})
include V

theorem theta_add (a : IsBoundedDivisor S π u) (b : IsBoundedDivisor S π v) (x) : theta I π (u + v) x = theta I π u x + theta I π v x := by
  simp only [theta, I.add (a.proper V div_monomial) (b.proper V div_monomial), smul_add, sum_add_distrib]

theorem theta_small (a : IsBoundedDivisor S π u) (s : Small S.chain (v - u)) (x) : theta I π v x = theta I π u x := by
  simp only [theta, deg_small I (a.proper V div_monomial) s]

def cycleMap : tame S π →ₗ[ℝ] E where
  toFun g := cycle I π g
  map_add' a b := by simp only [cycle, Submodule.coe_add, add_mul, theta_add I V (a.2 _) (b.2 _), sum_add_distrib]
  map_smul' r a := by simp [cycle, theta, I.smul r ((a.2 _).proper V div_monomial), smul_sum, smul_comm r]

theorem cycle_congr (h : u ∈ tame S π) (s : Small S.chain ((v - u) * π.e)) : cycle I π v = cycle I π u :=
  sum_congr rfl fun x _ => theta_small I V (h x) (s.of_le fun p => by
    rw [← sub_mul]; simp only [Pi.mul_apply, abs_mul]; gcongr; exacts [part_nonneg x p, (part_le x p).trans inf_le_left]) x

theorem deg_slide (a : IsBoundedDivisor S π u) (b : IsBoundedDivisor S π v) (o : 0 ≤ v) (w : g ∈ labelled π) (d : ∀ v ∈ l, S.IsDiv v) :
    I.deg (u ::ₘ (g * v) ::ₘ l) = I.deg ((g * u) ::ₘ v ::ₘ l) := by
  have e := Multiset.forall_mem_cons.2 ⟨b.1, d⟩
  have h {u} (a : IsBoundedDivisor S π u) : I.deg (u⁺ ::ₘ (g * v) ::ₘ l) = I.deg ((g * u⁺) ::ₘ v ::ₘ l) := by
    simpa using deg_move (ω := 1) I (isWeights π) (isWeights π) subset_rfl (weighs a.pos.2) (weighs b.2) (posPart_nonneg u) o (a.pos.proper V e) ((isWeights π).const 1) w
  rw [deg_parts I (a.proper V (Multiset.forall_mem_cons.2 ⟨(b.mul w).1, d⟩)), h a, ← posPart_neg, h a.neg, sub_eq_iff_eq_add,
    ← I.add ((a.mul w).proper V e) ((a.neg.pos.mul w).proper V e), ← mul_add, posPart_neg, ← sub_eq_iff_eq_add.1 (posPart_sub_negPart u)]

theorem move_all (a : IsBoundedDivisor S π u) (b : ∀ v ∈ m, IsBoundedDivisor S π v ∧ 0 ≤ v) (w : g ∈ labelled π) (d : ∀ v ∈ l, S.IsDiv v) :
    I.deg (u ::ₘ (m.map (g * ·) + l)) = I.deg ((g ^ m.card * u) ::ₘ (m + l)) := by
  induction m using Multiset.induction generalizing u l with
  | empty => simp
  | cons v m ih =>
    obtain ⟨c, b'⟩ := Multiset.forall_mem_cons.1 b
    rw [Multiset.map_cons, Multiset.cons_add, deg_slide I V a c.1 c.2 w, ← Multiset.add_cons, ih (a.mul w) b' (Multiset.forall_mem_cons.2 ⟨c.1.1, d⟩)]
    · simp [pow_succ, mul_assoc]
    · exact fun x e => (Multiset.mem_add.1 e).elim (Multiset.forall_mem_map_iff.2 (fun y e => ((b' y e).1.mul w).1) x) (d x)

theorem theta_mirror {X x} (a : IsBoundedDivisor S π u) (w : g ∈ labelled π) (dX : S.IsDiv X) (de : S.IsDiv e) (dv : S.IsDiv v)
    (same : ∀ {m}, (∀ y ∈ m, S.IsDiv y) → I.deg ((X - v) ::ₘ u ::ₘ m) = 0) (ze : S.Null {e - g * π.e, u}) (zv : S.Null {v - g * (π.e + π.b x.2), u})
    (flat : Half.FlatOn S u (π.e + π.b x.2 + π.a x.1)) :
    ∑ p ∈ range k, I.deg (.replicate p X + .replicate (k - 1 - p) (X - e) + {u}) = (-1 : ℝ) ^ (k - 1) • theta I π (g ^ (k - 1) * u) x := by
  obtain ⟨R⟩ : Nonempty (ClassesOn I {u}) := inferInstance
  have U : S.Proper {u} := a.proper (l := 0) V (by simp)
  have zero {f} (d : S.IsDiv f) (z : ∀ {m}, (∀ y ∈ m, S.IsDiv y) → I.deg (f ::ₘ u ::ₘ m) = 0) : R.cl f = 0 :=
    R.ext fun m k => by rw [R.num_cons d k, add_comm, Multiset.singleton_add, z k, zero_mul, map_zero]
  have null {f f'} (d : S.IsDiv f) (d' : S.IsDiv f') (z : S.Null {f - f', u}) : R.cl f = R.cl f' := sub_eq_zero.1 <| R.cl_sub U d d' ▸
    zero (d.sub d') fun k => I.null (by simpa using ⟨d.sub d', a.1, k⟩) (isLower_null z (.of_subset fun _ => by simp; tauto))
  have eb : IsBoundedDivisor S π _ := on_e.add (on_b x.2)
  have ga := ((on_a (S := S) x.1).mul w).1
  have gb := ((on_b (S := S) x.2).mul w).1
  have link := zero ((eb.add (on_a x.1)).mul w).1 fun {m} k => by
    obtain ⟨B, b⟩ := w.1
    rw [Multiset.cons_swap, deg_slide I V a (eb.add (on_a _)) (add_nonneg (add_nonneg π.isLabel.nonneg (π.right.nonneg _)) (π.left.nonneg _)) w k, Multiset.cons_swap]
    exact flat.deg_eq I ((a.mul w).proper V k) (eb.add (on_a _)).1 (Multiset.mem_cons_self ..) .zero B fun p => by
      simpa using mul_le_mul_of_nonneg_right (b p) (abs_nonneg (u p))
  have e₁ := zero (dX.sub dv) same
  have e₂ := null dv (eb.mul w).1 zv
  rw [R.cl_sub U dX dv] at e₁
  rw [mul_add, R.cl_add U (eb.mul w).1 ga] at link
  have left : R.cl X = -R.cl (g * π.a x.1) := by linear_combination e₁ + e₂ + link
  rw [mul_add, R.cl_add U (on_e.mul w).1 gb] at e₂
  have right : R.cl (X - e) = R.cl (g * π.b x.2) := by linear_combination R.cl_sub U dX de + e₁ + e₂ - null de (on_e.mul w).1 ze
  rw [theta, smul_sum]
  refine sum_congr rfl fun p lt => ?_
  obtain ⟨q, eq⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt (mem_range.1 lt))
  have mv := move_all (l := 0) I V a (on_monomial (x := x) (p := p) (q := q)) w (by simp)
  rw [add_zero, add_zero, ← Multiset.singleton_add u, add_comm, ← R.num_prod (Multiset.forall_mem_map_iff.2 fun y e => ((on_monomial y e).1.mul w).1),
    show (monomial π x p q).card = p + q by simp [monomial]] at mv
  rw [eq, Nat.add_sub_cancel_left, ← mv, smul_smul, pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one, ← R.num_prod fun y m => by
    obtain m | m := Multiset.mem_add.1 m <;> rw [Multiset.eq_of_mem_replicate m]; exacts [dX, dX.sub de]]
  obtain h | h := p.even_or_odd <;> simp [monomial, left, right, h.neg_pow]

end FormsAsCovers.Boundary.FinitePlaceVanishing
