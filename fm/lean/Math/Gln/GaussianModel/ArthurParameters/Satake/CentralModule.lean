import Gln.GaussianModel.ArthurParameters.Satake.DividedDifferences
import Gln.GaussianModel.ArthurParameters.Satake.UnitaryRepresentation
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.Lagrange

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι m n k : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {d : ℤ}

variable (ι) in
def cst {k k' : Type} : Matrix k k' ℂ →ₗ[ℂ] Matrix k k' (Frac ι) := (Algebra.linearMap ℂ _).mapMatrix

@[simp] theorem cst_apply {k'} (A : Matrix k k' ℂ) (a b) : cst ι A a b = algebraMap ℂ _ (A a b) := rfl

theorem cst_mul {k'} (A : Matrix k m ℂ) (B : Matrix m k' ℂ) : cst ι (A * B) = cst ι A * cst ι B := Matrix.map_mul (f := algebraMap ℂ (Frac ι))

@[simp] theorem cst_one : cst ι (1 : Matrix m m ℂ) = 1 := by ext; simp [one_apply]

theorem const_mem_forms (c : ℂ) (h : c ≠ 0 → d = 0) : algebraMap ℂ _ c ∈ forms ι d := by
  obtain rfl | ne := eq_or_ne c 0
  exacts [by simp, h ne ▸ SetLike.algebraMap_mem_graded _ c]

theorem sum_eq_of_pow {F : Type} [Field F] {a x : m → F} {b y : n → F} (h : ∀ k : ℕ, ∑ i, a i * x i ^ k = ∑ j, b j * y j ^ k) (f : F → F) :
    ∑ i, a i * f (x i) = ∑ j, b j * f (y j) := by
  classical
  have e (i : m ⊕ n) := (Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) (Finset.mem_image_of_mem (Sum.elim x y) (Finset.mem_univ i))).symm
  generalize Lagrange.interpolate _ id f = p at e
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, id] at e
  simp only [e, p.eval_eq_sum_range, Finset.mul_sum, mul_left_comm _ (p.coeff _), Finset.sum_comm (t := Finset.range _)]
  simp only [← Finset.mul_sum, h]

namespace Level
variable (l : Level C) (V : Rep C m) (W : Rep C n)

def Tri (ν : m → ι → ℤ) (T : Matrix m m (Frac ι)) : Prop := ∀ y x, ht (ν y) ≤ ht (ν x) → T y x = if y = x then -l.κ (ν x) else 0

variable {l} in
theorem Tri.le {ν ν' T T'} {A : Matrix n m (Frac ι)} (p : l.Tri ν T) (q : l.Tri ν' T') (h : T' * A = A * T) {y x} (ne : A y x ≠ 0) : ν' y = ν x ∨ ht (ν x) < ht (ν' y) := by
  by_contra! no
  obtain ⟨⟨y, x⟩, ⟨ne, a, b⟩, min⟩ := Set.exists_min_image {p : n × m | A p.1 p.2 ≠ 0 ∧ ν' p.1 ≠ ν p.2 ∧ ht (ν' p.1) ≤ ht (ν p.2)} (fun p => ht (ν' p.1) - ht (ν p.2))
    (Set.toFinite _) ⟨(y, x), ne, no⟩
  dsimp at ne a b
  have z (y' x') (lt : ht (ν' y') - ht (ν x') < ht (ν' y) - ht (ν x)) : A y' x' = 0 := by_contra fun n => (min (y', x') ⟨n, by grind only, by grind only⟩).not_gt lt
  have := congr($h y x)
  rw [mul_apply, mul_apply, Fintype.sum_eq_single y fun c n => ?_, Fintype.sum_eq_single x fun c n => ?_] at this
  · simp [p x x le_rfl, q y y le_rfl, mul_comm (A y x), ne, l.inj.eq_iff, a] at this
  · have := p c x; have := z y c; grind only
  · have := q y c; have := z c x; grind only

variable {l} in
theorem Tri.trace_pow {ν T} {A : Matrix m m (Frac ι)} (p : l.Tri ν T) (h : T * A = A * T) (k : ℕ) : (A * T ^ k).trace = ∑ a, A a a * (-l.κ (ν a)) ^ k := by
  refine Finset.sum_congr rfl fun a _ => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, ← ih, diag_apply, mul_apply, Fintype.sum_eq_single a fun c n => ?_, p a a le_rfl]; · simp
    have := p c a; have := p.le p (Commute.mul_right h (.self_pow T k)) (y := a) (x := c); rw [mul_eq_zero]; grind only

def op : Matrix m m (Frac ι) := cst ι (∑ i, V.e i) - diagonal fun a => l.κ (V.wt a)

abbrev Z : Mod C m := .central C (fun a => ht (V.wt a)) (l.op V)

variable {V} in
theorem ht_e {a b} (ne : (∑ i, V.e i) a b ≠ 0) : ht (V.wt a) = ht (V.wt b) + 1 := by
  obtain ⟨i, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.sum_apply a b _ V.e ▸ ne); simp [V.wt_e i a b ne]

theorem op_apply (a b) : l.op V a b = algebraMap ℂ _ ((∑ i, V.e i) a b) - if a = b then l.κ (V.wt a) else 0 := rfl

theorem tri : l.Tri V.wt (l.op V) := fun a b le => by rw [op_apply, of_not_not (mt ht_e (by omega))]; split_ifs <;> simp [*]

theorem isMap_op : IsMap (l.Z V) (l.Z V) 1 (l.op V) := ⟨isHom_free.2 fun a b => sub_mem (const_mem_forms _ fun ne => by have := ht_e ne; omega)
  (by by_cases e : a = b <;> simp [e, l.mem, diagonal_apply]), rfl⟩

theorem op_tensor : l.op (V.tensor W) = both (l.op V) (l.op W) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩; by_cases p : a = b <;> by_cases q : a' = b' <;> simp [op_apply, both_apply, Matrix.sum_apply, p, q, Finset.sum_add_distrib]; ring

theorem op_dual : l.op V.dual = -(l.op V)ᵀ := by ext a b; by_cases p : a = b <;> simp [op_apply, Matrix.sum_apply, p, eq_comm (a := b)]; ring

@[simp] theorem op_unit : l.op (.unit C) = 0 := by simp [op]

theorem iso_tensor : Iso ((l.Z V).tensor (l.Z W)) (l.Z (V.tensor W)) (.refl _) :=
  ⟨⟨by simp, by simp [Obj.mem_free_tensor, Obj.mem_free, sub_sub]⟩, by simp [op_tensor, Mod.tensor_op, both]⟩

variable {V W}

theorem isMap_cst {A} (h : V.Maps W A) : IsMap (l.Z V) (l.Z W) 0 (cst ι A) := by
  refine ⟨isHom_free.2 fun a b => const_mem_forms _ fun ne => by simp [h.wt ne], ?_⟩
  simp only [Mod.central_op, op, Matrix.sub_mul, Matrix.mul_sub, ← cst_mul, Matrix.sum_mul, Matrix.mul_sum, show ∀ i, W.e i * A = A * V.e i from (h <| .inl ·), sub_right_inj]
  ext a b; by_cases z : A a b = 0; simp [z]; simp [h.wt z, mul_comm]

variable {l}

theorem exists_cst {A} (h : IsMap (l.Z V) (l.Z V) d A) (le : d ≤ 0) : ∃ B, V.Maps V B ∧ A = cst ι B ∧ (d < 0 → B = 0) := by
  have m := isHom_free.1 h.1
  have k {a b} (ne : A a b ≠ 0) : d = 0 ∧ V.wt a = V.wt b := by have := (l.tri V).le (l.tri V) h.2 ne; have := mt (forms_le (m a b)).1 ne; grind only
  have e : A = cst ι (A.map origin) := Matrix.ext fun a b => by
    by_cases z : A a b = 0
    · simp [z]
    obtain ⟨c, e⟩ := forms_zero (r := A a b) (by simpa [k z] using m a b)
    simp [e, Algebra.algebraMap_eq_smul_one]
  generalize A.map origin = B at e; subst e
  have k {a b} (ne : B a b ≠ 0) := @k a b (by simpa)
  refine ⟨B, Rep.maps_of_commute (fun _ _ ne => (k ne).2) (Matrix.ext fun a b => (algebraMap ℂ (Frac ι)).injective ?_), rfl,
    fun lt => Matrix.ext fun a b => by_contra fun ne => lt.ne (k ne).1⟩
  have := h.2
  simp only [Mod.central_op, op, Matrix.sub_mul, Matrix.mul_sub, ← cst_mul] at this
  have := congr($this a b)
  by_cases z : B a b = 0; simpa [z] using this; simpa [(k z).2, mul_comm] using this

variable (l V) in
structure IsTwist (w : C.Weyl) (n : Matrix m m (Frac ι)) : Prop where
  hom : IsHom (l.Z V).toObj (l.Z V).toObj 0 n
  low (a b) : ht (V.wt b) ≤ ht (V.wt a) → n a b = if a = b then 1 else 0
  comm : l.op V * n = n * fin w • l.op V
  natural {P} : V.Maps V P → Commute (cst ι P) n

@[simp] theorem _root_.ArthurParameters.Satake.act_cst (w : C.AffWeyl) (P : Matrix m n ℂ) : w • cst ι P = cst ι P := by ext; simp

theorem isHom_act {A} (h : IsHom (l.Z V).toObj (l.Z W).toObj d A) (w : C.AffWeyl) : IsHom (l.Z V).toObj (l.Z W).toObj d (w • A) :=
  isHom_free.2 fun a b => smul_mem_forms w (isHom_free.1 h a b)

theorem IsTwist.mul {v w A B} (p : l.IsTwist V v A) (q : l.IsTwist V w B) : l.IsTwist V (v * w) (A * fin v • B) where
  hom := p.hom.mul (isHom_act q.hom _)
  low a b le := by
    rw [mul_apply, Fintype.sum_eq_single a fun c n => ?_]; · simp [p.low a a le_rfl, q.low a b le]
    obtain k | k := le_or_gt (ht (V.wt c)) (ht (V.wt a))
    exacts [by simp [p.low a c k, n.symm], by simp [q.low c b (by omega), show c ≠ b by grind only]]
  comm := by rw [← mul_assoc, p.comm, mul_assoc, ← act_mul, q.comm]; simp [mul_assoc, mul_smul]
  natural h := (p.natural h).mul_right (by simpa [commute_iff_eq] using congr(fin v • $((q.natural h).eq)))

theorem IsTwist.eq_one {A} (p : l.IsTwist V 1 A) : A = 1 := Matrix.ext fun a b => by
  have := (l.tri V).le (l.tri V) (A := A) (by simpa using p.comm) (y := a) (x := b); have := p.low a b; rw [one_apply]; grind only

theorem mul_exp {R : Type} [Ring R] [Algebra ℚ R] {a x y : R} (nil : IsNilpotent a) {z} (p : x * a - a * x = y) (q : y * a - a * y = 2 • z) (r : z * a = a * z) :
    x * IsNilpotent.exp a = IsNilpotent.exp a * (x + y + z) := by
  have l := (LinearMap.isNilpotent_mulLeft_iff ℚ a).2 nil
  have c := LinearMap.commute_mulLeft_right (R := ℚ) a a
  have d := c.symm.isNilpotent_sub ((LinearMap.isNilpotent_mulRight_iff ℚ a).2 nil) l
  have e := IsNilpotent.exp_smul_eq_sum (m := x) (k := 3) (by simp only [pow_succ, pow_zero, one_mul, Module.End.smul_def, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, p, q, smul_mul_assoc, mul_smul_comm, r, sub_self]) d
  have := congr($(IsNilpotent.exp_add_of_commute (c.sub_right (.refl _)) l d) x)
  simp only [Finset.sum_range_succ, pow_succ, pow_zero, one_mul, Module.End.smul_def, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, p, q] at e
  obtain ⟨k, nil⟩ := nil
  rw [add_sub_cancel, Module.End.mul_apply, e.trans (show _ = x + y + z by simp [-nsmul_eq_mul]; module), IsNilpotent.exp_eq_sum (k := k) (by simp [nil]),
    IsNilpotent.exp_eq_sum (k := k) (by simp [nil])] at this
  simpa [IsNilpotent.exp_eq_sum nil, Finset.mul_sum, Finset.sum_mul, -map_add] using this

variable (l V)

theorem exists_simple (i) : ∃ n, l.IsTwist V (C.s i) n ∧ IsHom (l.Z V).toObj (l.Z V).toObj (-1) ((wt (C.A i))⁻¹ • (n - 1)) := by
  have low (k : ℕ) (a b) (ne : (V.f i ^ k) a b ≠ 0) : ht (V.wt b) = ht (V.wt a) + k := by
    induction k generalizing b with
    | zero => simp [show a = b by simpa [one_apply] using ne]
    | succ k ih =>
      obtain ⟨c, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      have := ih c (left_ne_zero_of_mul ne); simp [V.wt_f i c b (right_ne_zero_of_mul ne)] at this; omega
  obtain ⟨N, le⟩ := Finite.exists_le fun p : m × m => (ht (V.wt p.1) - ht (V.wt p.2)).toNat
  obtain ⟨z, -, ratio⟩ := l.exists_ratio (C.simple i)
  set c := l.κ (C.simple i).co with hc
  have pow (k : ℕ) : (c • cst ι (V.f i)) ^ k = c ^ k • cst ι (V.f i ^ k) := by rw [smul_pow]; congr 1; induction k <;> simp [pow_succ, cst_mul, *]
  have nil : (c • cst ι (V.f i)) ^ (N + 1) = 0 := by
    rw [pow, show V.f i ^ (N + 1) = 0 from Matrix.ext fun a b => by_contra fun ne => by have := low _ a b ne; have := le (b, a); grind only]; simp
  have entry (a b) : (IsNilpotent.exp (c • cst ι (V.f i)) - 1) a b = ∑ k ∈ .range N, ((k + 1).factorial : ℂ)⁻¹ • (c ^ (k + 1) * algebraMap ℂ _ ((V.f i ^ (k + 1)) a b)) := by
    simp [IsNilpotent.exp_eq_sum nil, Finset.sum_range_succ', pow, Matrix.sum_apply, inv_natCast_smul_eq ℚ ℂ]
  have ne : wt (C.A i) ≠ 0 := wt_ne_zero (C.simple i)
  have hom : IsHom (l.Z V).toObj (l.Z V).toObj (-1) ((wt (C.A i))⁻¹ • (IsNilpotent.exp (c • cst ι (V.f i)) - 1)) := isHom_free.2 fun a b => by
    rw [Matrix.smul_apply, entry, Finset.smul_sum]
    refine sum_mem fun k _ => ?_
    convert Submodule.smul_mem _ (((k + 1).factorial : ℂ)⁻¹ * z) (mul_mem_forms (d := ht (V.wt b) + -1 - ht (V.wt a)) (pow_mem_forms (r := c) (l.mem _) k)
      (const_mem_forms (d := ht (V.wt b) - 1 - ht (V.wt a) - k) _ fun ne => by have := low (k + 1) a b ne; omega)) using 1
    rw [pow_succ' c]; nth_rw 1 [ratio]; simp [mul_assoc, ne, smul_smul]
  refine ⟨_, ⟨((hom.left (wt_mem (C.A i)) (d := 0)).add .one).congr (by simp [ne]), fun a b le => ?_, ?_, fun h => by
    exact .sum_right _ _ _ fun k _ => .smul_right (.pow_right (.smul_right (Commute.map (h (.inr i)).symm (algebraMap ℂ (Frac ι)).mapMatrix) _) _) _⟩, hom⟩
  · refine sub_eq_zero.1 ((entry a b).trans (Finset.sum_eq_zero fun k _ => ?_))
    simp [of_not_not (mt (low (k + 1) a b) (by omega))]
  have diag (f : (ι → ℤ) →+ Frac ι) : diagonal (f <| V.wt ·) * cst ι (V.f i) = cst ι (V.f i) * diagonal (f <| V.wt ·) - f (Pi.single i 1) • cst ι (V.f i) := by
    ext a b; by_cases z : V.f i a b = 0; simp [z]; simp [V.wt_f i a b z]; ring
  let h : (ι → ℤ) →+ Frac ι := .mk' (fun ν => (C.A i ⬝ᵥ ν : ℤ)) (by simp)
  have lie : cst ι (∑ j, V.e j) * cst ι (V.f i) = diagonal (h <| V.wt ·) + cst ι (V.f i) * cst ι (∑ j, V.e j) := by
    rw [← sub_eq_iff_eq_add, ← cst_mul, ← cst_mul, ← map_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    ext; simp [V.lie, diagonal_apply, h, apply_ite (algebraMap ℂ (Frac ι)), -map_sum]
  have act : fin (C.s i) • l.op V = l.op V + c • diagonal (h <| V.wt ·) := by
    ext a b; by_cases e : a = b <;> simp [op_apply, e, smul_sub, l.smul, Root.refl_co, h, diagonal_apply, hc, -zsmul_eq_mul]; ring
  rw [mul_exp ⟨_, nil⟩ (y := c • diagonal (h <| V.wt ·) + c • c • cst ι (V.f i)) (z := -(c • c • cst ι (V.f i))), act]
  · congr 1; abel
  · simp only [op, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, lie, diag, hc, simple_co]; module
  · simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, diag, show h (Pi.single i 1) = 2 by simp [h]]; module
  · simp

theorem exists_twist (w) : ∃ n, l.IsTwist V w n := by
  induction w using Weyl.induction with
  | one => exact ⟨1, .one, fun _ _ _ => rfl, by simp, by simp⟩
  | step i w ih => exact ⟨_, (l.exists_simple V i).choose_spec.1.mul ih.choose_spec⟩

def twist (w : C.Weyl) : Matrix m m (Frac ι) := (l.exists_twist V w).choose

theorem isTwist (w) : l.IsTwist V w (l.twist V w) := (l.exists_twist V w).choose_spec

theorem twist_inv (w) : l.twist V w * fin w • l.twist V w⁻¹ = 1 := IsTwist.eq_one (mul_inv_cancel w ▸ (l.isTwist V w).mul (l.isTwist V _))

variable {l V} in
theorem IsTwist.eq {w n} (h : l.IsTwist V w n) : l.twist V w = n :=
  (left_inv_eq_right_inv (IsTwist.eq_one (mul_inv_cancel w ▸ h.mul (l.isTwist V _))) (mul_eq_one_comm.1 (l.twist_inv V w))).symm

theorem twist_mul (v w) : l.twist V (v * w) = l.twist V v * fin v • l.twist V w := ((l.isTwist V v).mul (l.isTwist V w)).eq

theorem twist_diff (α : C.Root) (w) : IsHom (l.Z V).toObj (l.Z V).toObj (-1) ((wt α.wt)⁻¹ • (l.twist V w - l.twist V (α.refl * w))) := by
  obtain ⟨y, i, rfl⟩ := α.exists_simple
  obtain ⟨w, rfl⟩ := mul_left_surjective y w
  obtain ⟨n, t, h⟩ := l.exists_simple V i
  have p := (l.isTwist V w).hom
  have q : IsHom (l.Z V).toObj (l.Z V).toObj (-1) ((wt (C.A i))⁻¹ • (l.twist V w - fin (C.s i) • l.twist V w)) := isHom_free.2 fun a b => by
    convert diff_mem (C.simple i) (isHom_free.1 p a b) using 1; exacts [by congr 1; ring, by simp [div_eq_inv_mul]]
  refine ((l.isTwist V y).hom.mul (isHom_act (q.sub (h.mul (isHom_act p (fin (C.s i))))) (fin y)) rfl).congr ?_
  rw [Root.refl_smul, mul_assoc, inv_mul_cancel_left, mul_assoc]
  simp [twist_mul, t.eq, ← smul_sub, sub_mul]; simp [smul_sub, mul_sub]

theorem twist_mem (a b) : (l.twist V · a b) ∈ classes C (ht (V.wt b) - ht (V.wt a)) :=
  ⟨fun w => by simpa using isHom_free.1 (l.isTwist V w).hom a b, fun α w => by
    convert isHom_free.1 (l.twist_diff V α w) a b using 1; exacts [by congr 1; ring, by simp [div_eq_inv_mul]]⟩

theorem isTurn (α : C.Root) : IsTurn (l.Z V) α (l.twist V α.refl) := ⟨by simpa using l.twist_inv V α.refl, (l.isTwist V _).comm, fun {d v} m => by
  have p : fin α.refl • v ∈ (l.Z V).L d := Obj.mem_free.2 fun a => smul_mem_forms _ (Obj.mem_free.1 m a)
  refine Obj.congr (add_mem (Obj.mem_free.2 fun a => sub_right_comm d _ 1 ▸ diff_mem α (Obj.mem_free.1 m a)) ((l.twist_diff V α 1).mem (j := d - 1) p)) fun a => ?_
  simp [(l.isTwist V 1).eq_one, smul_mulVec, sub_mulVec]; ring⟩

variable {V} in
include l in
theorem sum_weights {P} (h : V.Maps V P) (w : C.Weyl) (f : (ι → ℤ) → Frac ι) : ∑ a, P a a • f (w.co (V.wt a)) = ∑ a, P a a • f (V.wt a) := by
  have t := l.isTwist V w
  have inj : Function.Injective (-l.κ ·) := neg_injective.comp l.inj
  simp only [Algebra.smul_def, ← inj.extend_apply f 0]
  refine sum_eq_of_pow (fun k => ?_) _
  have pow : fin w • l.op V ^ k = (fin w • l.op V) ^ k := by induction k <;> simp [pow_succ, *]
  have : fin w • (cst ι P * l.op V ^ k).trace = (cst ι P * l.op V ^ k).trace := by
    rw [← trace_smul, ← mul_one (cst ι P * _), act_mul, act_one, mul_one, ← l.twist_inv V w, ← mul_assoc,
      ← (SemiconjBy.mul_right (t.natural h).symm (.pow_right t.comm.symm k)).eq, trace_mul_cycle, mul_eq_one_comm.1 (l.twist_inv V w)]
    simp [pow]
  simpa [(l.tri V).trace_pow (l.isMap_cst h).2, Finset.smul_sum, l.smul] using this

end Level
end ArthurParameters.Satake
