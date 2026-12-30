import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers.Hurwitz
open Function

variable {B ι : Type} [Group B] {U : Subgroup B} {x y p q : B} {f : B → Prop}

theorem sheet_eq_iff : (y : B ⧸ U) = x ↔ ∃ u : U, y = x * u :=
  ⟨fun h => ⟨⟨x⁻¹ * y, QuotientGroup.eq.1 h.symm⟩, by simp⟩, by rintro ⟨u, rfl⟩; simp⟩

theorem sheet_mul (x : B) (u : U) : ((x * u : B) : B ⧸ U) = x := by simp

variable (U) in
theorem sheet_cases (x y : B) : (∃ u : U, y = x * u) ∨ (y : B ⧸ U) ≠ x := (em _).imp_left sheet_eq_iff.1

open Classical in
variable (U) in
def move (x y p : B) : B :=
  if (p : B ⧸ U) = x then y * x⁻¹ * p else if (p : B ⧸ U) = y then x * y⁻¹ * p else p

theorem move_mul (x y p : B) (u : U) : move U x y (p * u) = move U x y p * u := by
  rw [move, move, sheet_mul]; simp [mul_assoc]

@[simp] theorem move_left : move U x y x = y := by simp [move]

theorem move_right (h : (y : B ⧸ U) ≠ x) : move U x y y = x := by simp [move, h]

theorem move_of_ne (hx : (p : B ⧸ U) ≠ x) (hy : (p : B ⧸ U) ≠ y) : move U x y p = p := by simp [move, hx, hy]

theorem move_comm (h : (y : B ⧸ U) ≠ x) : move U x y p = move U y x p := by
  unfold move; grind

variable (U) in
theorem move_cases (x y p : B) : (∃ u : U, p = x * u) ∨ ((y : B ⧸ U) ≠ x ∧ ∃ u : U, p = y * u) ∨
    (p : B ⧸ U) ≠ x ∧ (p : B ⧸ U) ≠ y := by
  simp only [← sheet_eq_iff]; grind

theorem move_move (x y p : B) : move U y x (move U x y p) = p := by
  obtain ⟨u, rfl⟩ | ⟨h, u, rfl⟩ | ⟨hx, hy⟩ := move_cases U x y p
  · simp [move_mul]
  · simp [move_mul, move_right h, move_right h.symm]
  · rw [move_of_ne hx hy, move_of_ne hy hx]

variable (U) in
def values (f : B → Prop) (x : B) (u : U) : Prop := f (x * u)

theorem values_mul (h : values U f x = values U f y) (u : U) : values U f (x * u) = values U f (y * u) :=
  funext fun v => by simpa [values, mul_assoc] using congrFun h (u * v)

theorem values_mul_iff (u : U) : values U f (x * u) = values U f (y * u) ↔ values U f x = values U f y :=
  ⟨fun h => by simpa using values_mul h u⁻¹, (values_mul · u)⟩

variable (U) in
def periods (f : B → Prop) (x : B) : Subgroup U where
  carrier := {u | values U f (x * u) = values U f x}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by simpa [mul_assoc] using (values_mul hu v).trans hv
  inv_mem' {u} hu := by simpa using (values_mul hu u⁻¹).symm

theorem mem_periods {u : U} : u ∈ periods U f x ↔ values U f (x * u) = values U f x := .rfl

variable (U ι) in
@[ext] structure System where
  perm : Equiv.Perm B
  perm_mul : ∀ x (u : U), perm (x * u) = perm x * u
  flat : Set (B → Prop)
  flat_perm : ∀ f ∈ flat, ∀ x, f (perm x) = f x
  weight : ℕ
  cusps : Multiset ι

@[simps] instance instOneSystem : One (System ι U) := ⟨1, by simp, .univ, by simp, 0, 0⟩

@[simps] instance instMulSystem : Mul (System ι U) where
  mul m n := ⟨m.perm * n.perm, by simp [System.perm_mul], m.flat ∩ n.flat,
    fun f h _ => (m.flat_perm f h.1 _).trans (n.flat_perm f h.2 _), m.weight + n.weight, m.cusps + n.cusps⟩

instance instMonoidSystem : Monoid (System ι U) where
  mul_assoc _ _ _ := by ext1 <;> simp [mul_assoc, add_assoc, Set.inter_assoc]
  one_mul _ := by ext1 <;> simp
  mul_one _ := by ext1 <;> simp

@[simp] theorem System.sheet_perm (m : System ι U) : (m.perm y : B ⧸ U) = m.perm x ↔ (y : B ⧸ U) = x := by
  simp only [sheet_eq_iff, ← m.perm_mul, m.perm.injective.eq_iff]

@[simps flat weight cusps] def factor (x y : B) (S : Set U) (k : ℕ) (C : Multiset ι) : System ι U where
  perm := ⟨move U x y, move U y x, move_move x y, move_move y x⟩
  perm_mul := move_mul x y
  flat := {f | values U f y = values U f x ∧ ∀ u ∈ S, u ∈ periods U f x}
  flat_perm f hf p := by
    obtain ⟨u, rfl⟩ | ⟨h, u, rfl⟩ | ⟨hx, hy⟩ := move_cases U x y p
    · simpa [move_mul, values] using congrFun hf.1 u
    · simpa [move_mul, move_right h, values] using congrFun hf.1.symm u
    · simp [move_of_ne hx hy]
  weight := k
  cusps := C

variable {S : Set U} {k : ℕ} {C : Multiset ι} {m : System ι U}

@[simp] theorem factor_perm : (factor x y S k C).perm p = move U x y p := rfl

theorem mul_factor (m : System ι U) : m * factor x y S k C = factor (m.perm x) (m.perm y) S k C * m := by
  refine System.ext (Equiv.ext fun p => ?_) (Set.ext fun f => ?_) (add_comm ..) (add_comm ..)
  · obtain ⟨u, rfl⟩ | ⟨h, u, rfl⟩ | ⟨hx, hy⟩ := move_cases U x y p
    · simp [move_mul, m.perm_mul]
    · simp [move_mul, m.perm_mul, move_right, h]
    · simp [move_of_ne, hx, hy]
  · refine and_comm.trans (and_congr_left fun h => ?_)
    have (x : B) : values U f (m.perm x) = values U f x :=
      funext fun u => by simp only [values, ← m.perm_mul, m.flat_perm f h]
    simp [mem_periods, ← m.perm_mul, this]

abbrev exchange (x y : B) : System ι U := factor x y ∅ 1 0

theorem exchange_comm (h : (y : B ⧸ U) ≠ x) : (exchange x y : System ι U) = exchange y x :=
  System.ext (Equiv.ext fun _ => move_comm h) (by simp [eq_comm]) rfl rfl

theorem exchange_mul (u : U) : (exchange (x * u) y : System ι U) = exchange x (y * ↑u⁻¹) :=
  System.ext (Equiv.ext fun _ => by rw [factor_perm, factor_perm, move, move, sheet_mul, sheet_mul]; simp [mul_assoc])
    (by simp [← values_mul_iff (y := x) u]) rfl rfl

theorem factor_mul_exchange (h : (q : B ⧸ U) ≠ p) :
    factor x y S k C * exchange p q = exchange p q * factor (move U p q x) (move U p q y) S k C := by
  have (x : B) : move U p q (move U p q x) = x := by rw [move_comm h, move_move]
  rw [mul_factor (exchange p q)]; simp only [factor_perm, this]

theorem three_exchanges (h : (q : B ⧸ U) ≠ p) (a b : U) :
    (exchange p q : System ι U) * exchange p (q * a) * exchange p (q * b) =
      factor q (q * ↑(a⁻¹ * b * a⁻¹⁻¹ * b⁻¹)) {a⁻¹, b} 2 0 * exchange p (q * ↑(b * a⁻¹)) := by
  refine System.ext (Equiv.ext fun x => ?_) (Set.ext fun f => ?_) rfl (by simp)
  · obtain ⟨u, rfl⟩ | ⟨-, u, rfl⟩ | ⟨hx, hy⟩ := move_cases U p q x
    · simp [move, ← mul_assoc, h]
    · simp [move, ← mul_assoc, h, h.symm]
    · simp [move, ← mul_assoc, hx, hy]
  · constructor
    · rintro ⟨⟨⟨hq, -⟩, ha, -⟩, hb, -⟩
      have ha : a⁻¹ ∈ periods U f q := inv_mem (mem_periods.2 (ha.trans hq.symm))
      have hb : b ∈ periods U f q := hb.trans hq.symm
      exact ⟨⟨mem_periods.1 (mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)), by simp [ha, hb]⟩,
        (mem_periods.1 (mul_mem hb ha)).trans hq, by simp⟩
    · rintro ⟨⟨-, hS⟩, hq, -⟩
      obtain ⟨ha, hb⟩ : a ∈ periods U f q ∧ b ∈ periods U f q := by simpa using And.intro (hS a⁻¹) (hS b)
      simp [← hq, mem_periods.1 ha, mem_periods.1 hb, ← mem_periods.1 (mul_mem hb (inv_mem ha))]

variable (z : ι → U)

inductive IsBlock : U → Set U → ℕ → Multiset ι → Prop
  | handle (a b : U) : IsBlock (a * b * a⁻¹ * b⁻¹) {a, b} 2 0
  | cusp (i : ι) : IsBlock (z i) ∅ 1 {i}

inductive IsFactor (A : Set (B ⧸ U)) : System ι U → Prop
  | exchange {x y : B} (hx : ↑x ∈ A) (hy : ↑y ∈ A) (h : (y : B ⧸ U) ≠ x) : IsFactor A (exchange x y)
  | block {x : B} {v : U} {S k C} (hx : ↑x ∈ A) (h : IsBlock z v S k C) : IsFactor A (factor x (x * v) S k C)

def products (A : Set (B ⧸ U)) : Submonoid (System ι U) := .closure {m | IsFactor z A m}

variable {z} {A : Set (B ⧸ U)}

theorem IsFactor.mem (h : IsFactor z A m) : m ∈ products z A := Submonoid.subset_closure h

theorem perm_of_notMem (hm : m ∈ products z A) (hp : ↑p ∉ A) : m.perm p = p := by
  induction hm using Submonoid.closure_induction with
  | mem m h => cases h <;> exact move_of_ne (by grind) (by grind [sheet_mul])
  | one => rfl
  | mul m n _ _ hm hn => simp [hm, hn]

theorem perm_mem (hm : m ∈ products z A) (hp : ↑p ∈ A) : ↑(m.perm p) ∈ A :=
  by_contra fun h => h ((m.perm.injective (perm_of_notMem hm h)).symm ▸ hp)

theorem flat_congr (hm : m ∈ products z A) {f' : B → Prop} (h : ∀ x : B, ↑x ∈ A → f x = f' x) :
    f ∈ m.flat ↔ f' ∈ m.flat := by
  have (x : B) (hx : ↑x ∈ A) : values U f x = values U f' x := funext fun _ => h _ (by simpa)
  induction hm using Submonoid.closure_induction with
  | mem m h => cases h <;> simp [-Subtype.forall, mem_periods, *]
  | one => rfl
  | mul m n _ _ hm hn => exact and_congr hm hn

theorem IsFactor.cases (h : IsFactor z (insert ↑p A) m) : (∃ q : B, ↑q ∈ A ∧ m = Hurwitz.exchange p q) ∨
    IsFactor z A m ∨ ∃ (u v : U) (S k C : _), IsBlock z v S k C ∧ m = factor (p * u) (p * u * v) S k C := by
  cases h with
  | exchange hx hy h =>
    rcases hx with hx | hx
    · obtain ⟨u, rfl⟩ := sheet_eq_iff.1 hx
      exact .inl ⟨_, by grind [sheet_mul], exchange_mul u⟩
    rcases hy with hy | hy
    · obtain ⟨u, rfl⟩ := sheet_eq_iff.1 hy
      exact .inl ⟨_, by rwa [sheet_mul], (exchange_comm h).trans (exchange_mul u)⟩
    · exact .inr (.inl (.exchange hx hy h))
  | block hx h =>
    rcases hx with hx | hx
    · obtain ⟨u, rfl⟩ := sheet_eq_iff.1 hx
      exact .inr (.inr ⟨u, _, _, _, _, h, rfl⟩)
    · exact .inr (.inl (.block hx h))

theorem IsFactor.conj {a : System ι U} (ha : IsFactor z A a) (hm : m ∈ products z A) :
    ∃ b, IsFactor z A b ∧ m * a = b * m := by
  cases ha with
  | exchange hx hy h => exact ⟨_, .exchange (perm_mem hm hx) (perm_mem hm hy) (by simpa), mul_factor m⟩
  | block hx h => exact ⟨_, .block (perm_mem hm hx) h, by rw [mul_factor, m.perm_mul]⟩

section removal
variable (hp : ↑p ∉ A)
include hp

theorem exists_eq_mul_exchange (hm : m ∈ products z (insert ↑p A)) :
    (fun x : B => (x : B ⧸ U) = p) ∈ m.flat ∨
      ∃ n ∈ products z (insert ↑p A), ∃ q : B, ↑q ∈ A ∧ m = n * exchange p q := by
  induction hm using Submonoid.closure_induction_right with
  | one => exact .inl trivial
  | mul_right m hm a ha ih =>
    obtain ih | ⟨n, hn, q, hq, rfl⟩ := ih
    · obtain ⟨q, hq, rfl⟩ | h | ⟨u, v, S, k, C, -, rfl⟩ := IsFactor.cases ha
      · exact .inr ⟨m, hm, q, hq, rfl⟩
      · refine .inl ⟨ih, (flat_congr h.mem (f' := fun _ => False) (by grind)).2 ?_⟩
        cases h <;> exact ⟨rfl, fun _ _ => rfl⟩
      · exact .inl ⟨ih, by simp [-Subtype.forall, mem_periods, funext_iff, values]⟩
    · obtain ⟨b, hb, e⟩ := IsFactor.conj ha (IsFactor.exchange (x := p) (.inl rfl) (.inr hq) (by grind)).mem
      exact .inr ⟨n * b, mul_mem hn hb.mem, q, hq, by simp only [mul_assoc, e]⟩

theorem mul_exchange (hm : m ∈ products z A) : m * exchange p q = exchange p (m.perm q) * m := by
  rw [mul_factor, perm_of_notMem hm hp]

theorem IsFactor.pass (h : IsFactor z (insert ↑p A) m) (hq : ↑q ∈ A) :
    (∃ u : U, m = Hurwitz.exchange p (q * u)) ∨
      ∃ n ∈ products z A, ∃ r : B, ↑r ∈ A ∧ m * Hurwitz.exchange p q = Hurwitz.exchange p r * n := by
  have hqp : (q : B ⧸ U) ≠ p := by grind
  obtain ⟨r, hr, rfl⟩ | h | ⟨u, v, S, k, C, hb, rfl⟩ := h.cases
  · refine (sheet_cases U q r).imp (fun ⟨u, e⟩ => ⟨u, e ▸ rfl⟩) fun hrq =>
      ⟨_, (IsFactor.exchange hq hr hrq).mem, q, hq, ?_⟩
    rw [factor_mul_exchange hqp, move_left, move_of_ne (by grind) hrq]
  · exact .inr ⟨m, h.mem, _, perm_mem h.mem hq, mul_exchange hp h.mem⟩
  · refine .inr ⟨_, (IsFactor.block (x := q * u) (by simpa) hb).mem, q, hq, ?_⟩
    simp only [factor_mul_exchange hqp, move_mul, move_left]

theorem exists_two_exchanges (hm : m ∈ products z (insert ↑p A)) (hq : ↑q ∈ A) :
    ∃ n ∈ products z A, ∃ x : B, ↑x ∈ A ∧ (m * exchange p q = exchange p x * n ∨
      ∃ y : B, ↑y ∈ A ∧ m * exchange p q = exchange p x * exchange p y * n) := by
  induction hm using Submonoid.closure_induction_left with
  | one => exact ⟨1, one_mem _, q, hq, .inl (by simp)⟩
  | mul_left a ha m _ ih =>
    obtain ⟨n, hn, x, hx, e | ⟨y, hy, e⟩⟩ := ih <;> rw [mul_assoc a, e] <;> simp only [← mul_assoc] <;>
      obtain ⟨u, rfl⟩ | ⟨b, hb, r, hr, e⟩ := IsFactor.pass hp ha hx
    · exact ⟨n, hn, _, by simpa, .inr ⟨x, hx, rfl⟩⟩
    · exact ⟨b * n, mul_mem hb hn, r, hr, .inl (by rw [e, mul_assoc])⟩
    · obtain ⟨v, rfl⟩ | hyx := sheet_cases U (x * u) y
      · have hxu : ↑(x * u : B) ∈ A := by simpa
        have hb := (IsFactor.block hxu (.handle (z := z) u⁻¹⁻¹ v)).mem
        have e := three_exchanges (ι := ι) (p := p) (q := x * u) (by grind) u⁻¹ v
        rw [mul_exchange hp hb, show x * u * ↑u⁻¹ = x by simp] at e
        exact ⟨_, mul_mem hb hn, _, perm_mem hb ((sheet_mul _ (v * u⁻¹⁻¹)).symm ▸ hxu), .inl (by rw [e, mul_assoc])⟩
      · rw [sheet_mul] at hyx
        refine ⟨_, mul_mem (IsFactor.exchange hy hx hyx.symm).mem hn, x * u, by simpa, .inr ⟨y, hy, ?_⟩⟩
        rw [mul_assoc _ (exchange p x), factor_mul_exchange (by grind), move_left, move_of_ne (by grind) hyx.symm]
        simp only [mul_assoc]
    · refine ⟨b * n, mul_mem hb hn, r, hr, .inr ⟨_, perm_mem hb hy, ?_⟩⟩
      rw [e, mul_assoc _ b, mul_exchange hp hb]; simp only [mul_assoc]

end removal

variable (z A) in
structure IsSurface (m : System ι U) : Prop where
  mem : m ∈ products z A
  closed : m.perm = 1
  connected : ∀ f ∈ m.flat, ∀ x y : B, ↑x ∈ A → ↑y ∈ A → f x = f y

theorem IsSurface.remove (h : IsSurface z (insert ↑p A) m) (hp : ↑p ∉ A) (hq : ↑q ∈ A) :
    ∃ n, IsSurface z A n ∧ m.cusps = n.cusps ∧ m.weight = 2 + n.weight := by
  classical
  obtain hf | ⟨m, hm, r, hr, rfl⟩ := exists_eq_mul_exchange hp h.mem
  · have := h.connected _ hf p q (.inl rfl) (.inr hq)
    grind
  obtain ⟨n, hn, x, hx, e | ⟨y, hy, e⟩⟩ := exists_two_exchanges hp hm hr <;> rw [e] at h ⊢
  · have : x = p := by simpa [perm_of_notMem hn hp] using congr($h.closed p)
    grind
  obtain rfl : y = x := by
    simpa [perm_of_notMem hn hp, move_move, move_right (show (p : B ⧸ U) ≠ x by grind)] using
      congr(move U x p ($h.closed p))
  have hyp : (y : B ⧸ U) ≠ p := by grind
  refine ⟨n, ⟨hn, Equiv.ext fun w => ?_, fun f hf v w hv hw => ?_⟩, by simp, rfl⟩
  · exact (move_move p y _).symm.trans ((move_comm hyp).symm.trans congr($h.closed w))
  · let f' (w : B) := if ↑w ∈ A then f w else f (move U p y w)
    have : f' ∈ (exchange p y : System ι U).flat := by
      simp [-Subtype.forall, funext_iff, values, f', hp, hy, move_mul]
    simpa [f', hv, hw] using h.connected f' ⟨⟨this, this⟩, (flat_congr hn (by grind)).1 hf⟩ v w (.inr hv) (.inr hw)

theorem IsSurface.exists_one_sheet {T : Finset (B ⧸ U)} (hT : T.Nonempty) (h : IsSurface z T m) :
    ∃ (x : B) (n : _), IsSurface z {↑x} n ∧ m.cusps = n.cusps ∧ m.weight + 2 = n.weight + 2 * T.card := by
  induction hT using Finset.Nonempty.cons_induction generalizing m with
  | singleton d => exact ⟨d.out, m, by simpa using h, rfl, rfl⟩
  | cons d T hd hT ih =>
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective.exists.1 hT
    rw [Finset.coe_cons] at h
    obtain ⟨m', h', hc, hw⟩ := h.remove hd hq
    obtain ⟨x, n, hn, hc', hw'⟩ := ih h'
    exact ⟨x, n, hn, hc.trans hc', by rw [Finset.card_cons]; omega⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers.Hurwitz
