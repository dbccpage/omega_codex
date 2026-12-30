import Gln.GaussianModel.ArthurParameters.Satake.Composition
import Gln.GaussianModel.ArthurParameters.Satake.PrimeRoots

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

structure Half (C : Cartan ι) where
  S : C.AffRoot → Prop
  neg (b) : S (-b) ↔ ¬S b
  h : C.AffWeyl → ℤ
  lt {x b} : S b → (x • b).Pos → h x < h (x * b.refl)

namespace Half
variable (O : Half C) {s : C.Node} {x y : C.AffWeyl}

def ReflectionOrder : C.AffWeyl → C.AffWeyl → Prop := Relation.ReflTransGen fun x y => ∃ b, O.S b ∧ (x • b).Pos ∧ y = x * b.refl

def Low (s : C.Node) (x : C.AffWeyl) : Prop := O.S (x⁻¹ • s.aff)

@[simp] theorem low_mul : O.Low s (s.refl * x) ↔ ¬O.Low s x := by simp [Low, mul_smul, O.neg]

theorem total (x) (b : C.AffRoot) : O.ReflectionOrder x (x * b.refl) ∨ O.ReflectionOrder (x * b.refl) x := by
  wlog h : O.S b
  · simpa using this O x (-b) ((O.neg b).2 h)
  by_cases p : (x • b).Pos
  exacts [.inl (.single ⟨b, h, p, rfl⟩), .inr (.single ⟨b, h, by simpa [mul_smul], by simp [mul_assoc]⟩)]

variable {O}

theorem Low.le (h : O.Low s x) : O.ReflectionOrder x (s.refl * x) := .single ⟨_, h, by simp, by simp [AffRoot.refl_smul, ← mul_assoc]⟩

theorem ReflectionOrder.lt (h : O.ReflectionOrder x y) : x = y ∨ O.h x < O.h y := by
  induction h with
  | refl => simp
  | tail _ k ih => obtain ⟨b, p, q, rfl⟩ := k; have := O.lt p q; grind

theorem arrow (s : C.Node) {b : C.AffRoot} (q : (x • b).Pos) : x * b.refl = s.refl * x ∨ ((s.refl * x) • b).Pos :=
  open Classical in if e : x • b = s.aff then .inl (by simp [Node.refl, ← e, AffRoot.refl_smul]) else .inr (mul_smul s.refl x b ▸ s.smul_pos _ q e)

@[simp] theorem _root_.ArthurParameters.Satake.refl_mul_refl (a : C.AffRoot) (x) : a.refl * (a.refl * x) = x := step_mul_step a true x

theorem ReflectionOrder.mul (h : O.ReflectionOrder x y) (l : O.Low s x) : O.ReflectionOrder x (s.refl * y) := by
  induction h with
  | refl => exact l.le
  | tail h k ih =>
    obtain ⟨b, p, q, rfl⟩ := k
    obtain e | e := arrow s q
    exacts [by rw [e, refl_mul_refl]; exact h, ih.tail ⟨b, p, e, (mul_assoc ..).symm⟩]

theorem ReflectionOrder.coset (h : O.ReflectionOrder x y) (s : C.Node) : x = y ∨ O.Low s x ∧ y = s.refl * x ∨ O.h x + O.h (s.refl * x) < O.h y + O.h (s.refl * y) := by
  have : x = y ∨ y = s.refl * x ∨ O.h x + O.h (s.refl * x) < O.h y + O.h (s.refl * y) := by
    induction h with
    | refl => simp
    | @tail z _ _ k ih =>
      obtain ⟨b, p, q, rfl⟩ := k
      obtain e | e := arrow s q
      · rw [e]; obtain rfl | rfl | h := ih <;> simp; omega
      · have := O.lt p q; have := O.lt p e; right; right; obtain rfl | rfl | h := ih <;> simp_all [mul_assoc] <;> omega
  obtain e | rfl | e := this
  exacts [.inl e, open Classical in if l : O.Low s x then by simp [l] else by have p := (O.low_mul.2 l).le.lt; have := h.lt; rw [refl_mul_refl] at p; grind, .inr (.inr e)]

end Half

def Obj.rv (M : Obj C I) (v : I → Frac ι) (i : I) : Frac ι := (M.ep i)⁻¹ • v i

structure Coords (M : Obj C I) (deg : I → ℤ) (V : Matrix I I (Frac ι)) : Prop where
  mem {d v} : v ∈ M.L d ↔ ∀ k, (V *ᵥ M.rv v) k ∈ forms ι (d - deg k)
  walled (k i) : V k i ∈ walled C
  polys {d v} : v ∈ M.L d → ∀ i, v i ∈ polys ι

variable {M : Obj C I} {N : Obj C J} {deg : I → ℤ} {V U : Matrix I I (Frac ι)} {O : Half C}

theorem Coords.exists_inv (c : Coords M deg V) {p : I → I → Prop} (refl : ∀ i, p i i) (trans : ∀ {k j i}, p k j → p j i → p k i)
    (h : ∀ k i, V k i ≠ 0 → p k i) : ∃ U : Matrix I I _, (∀ k i, U k i ≠ 0 → p k i) ∧ V * U = 1 ∧ U * V = 1 := by
  have u : IsUnit V := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero V.mulVecLin).2 fun v e => funext fun i => by_contra fun ne => by
    have m := c.polys (d := 0) (v := fun j => M.ep j • ((δ * v i)⁻¹ • v) j) (c.mem.2 (by
      unfold Obj.rv; simp only [inv_smul_smul]; erw [mulVec_smul]; simp [show V *ᵥ v = 0 from e])) i
    have := mem_forms_of_mul (d := -1) (inv_smul_smul (M.ep i) (_ : Frac ι) ▸ smul_mem_polys (M.ep i)⁻¹ m) δ_mem δ_ne_zero (j := 0) (by
      convert one_mem_forms (ι := ι); have := δ_ne_zero (ι := ι); have : v i ≠ 0 := ne; simp; field_simp)
    exact ne (by simpa [δ_ne_zero] using forms_neg this))
  let S : Submodule (Frac ι) (Matrix I I (Frac ι)) := ⟨⟨⟨{A | ∀ k i, A k i ≠ 0 → p k i}, fun {A B} a b k i ne => by
    by_cases z : A k i = 0; exacts [b k i (by simpa [z] using ne), a k i z]⟩, by simp⟩, fun _ _ a k i ne => a k i (right_ne_zero_of_mul ne)⟩
  let f : S →ₗ[Frac ι] S := (LinearMap.mulLeft _ V).restrict fun A a k i ne =>
    let ⟨j, _, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    trans (h k j (left_ne_zero_of_mul z)) (a j i (right_ne_zero_of_mul z))
  obtain ⟨U, e⟩ := f.surjective_of_injective (fun _ _ e => Subtype.ext (u.mul_left_cancel congr($e.1)))
    ⟨1, fun k i ne => of_not_not (mt one_apply_ne ne) ▸ refl k⟩
  exact ⟨U, U.2, congr($e.1), mul_eq_one_comm.1 congr($e.1)⟩

theorem Coords.basis (c : Coords M deg V) (e : V * U = 1) (j) : (fun i => M.ep i • U i j) ∈ M.L (deg j) := c.mem.2 fun k => by
  rw [show (V *ᵥ M.rv fun i => M.ep i • U i j) k = (V * U) k j by simp [mulVec, dotProduct, Obj.rv, mul_apply], e]
  by_cases h : k = j <;> simp [h, one_mem_forms, one_apply]

variable (O M deg) in
def HasTriangularCoords : Prop := ∃ V, Coords M deg V ∧ ∀ k i, V k i ≠ 0 → O.ReflectionOrder (M.ep i) (M.ep k)

open Classical in
theorem Coords.hasTriangularCoords_of_height_lt (c : Coords M deg V) (h : C.AffWeyl → ℤ) (mono : ∀ {x y}, O.ReflectionOrder x y → x = y ∨ h x < h y)
    (tri : ∀ k i, V k i ≠ 0 → M.ep i = M.ep k ∨ h (M.ep i) < h (M.ep k)) : HasTriangularCoords M deg O := by
  have refl (x) : O.ReflectionOrder x x := .refl
  have trans {x y z} : O.ReflectionOrder x y → O.ReflectionOrder y z → O.ReflectionOrder x z := .trans
  suffices ∀ n : ℕ, ∃ V, Coords M deg V ∧ ∀ k i, V k i ≠ 0 → O.ReflectionOrder (M.ep i) (M.ep k) ∨ h (M.ep i) + n < h (M.ep k) by
    obtain ⟨n, le⟩ := Finite.exists_le fun x : I × I => h (M.ep x.1) - h (M.ep x.2)
    obtain ⟨V, c, t⟩ := this n.toNat
    exact ⟨V, c, fun k i ne => (t k i ne).resolve_right (by have := le (k, i); dsimp at this; omega)⟩
  intro n
  induction n with
  | zero => exact ⟨V, c, fun k i ne => (tri k i ne).imp (by grind) (by simp)⟩
  | succ n ih =>
  clear! V
  obtain ⟨V, c, t⟩ := ih
  obtain ⟨U, u, vu, uv⟩ := c.exists_inv (fun i => .inl (refl _)) (by grind) t
  let bad (k i) := ¬O.ReflectionOrder (M.ep i) (M.ep k) ∧ h (M.ep i) + n + 1 = h (M.ep k)
  let E : Matrix I I (Frac ι) := .of fun k j => if bad k j then ∑ z, (if M.ep z = M.ep j then V k z else 0) * U z j else 0
  have form (k j) : E k j ∈ forms ι (deg j - deg k) := by
    by_cases b : bad k j <;> simp only [E, of_apply, b, ite_true, ite_false, zero_mem]
    refine mem_of_apart (x := M.ep k) (y := M.ep j) (by grind) (fun a => by have := O.total (M.ep k) a; grind) (sum_mem fun z _ => mul_mem ?_ ?_) fun μ => ?_
    · split_ifs; exacts [c.walled .., zero_mem _]
    · simpa using mem_walled (C := C) (smul_mem_polys (M.ep z)⁻¹ (c.polys (c.basis vu j) z))
    convert c.mem.1 (sub_mem (M.left' (wt_mem μ) (c.basis vu j)) (M.right' (smul_mem_forms (M.ep k)⁻¹ (wt_mem μ)) (c.basis vu j))) k using 2
    · ring
    refine (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun z _ => ?_)
    obtain e | e | e | e : V k z = 0 ∨ U z j = 0 ∨ M.ep z = M.ep j ∨ M.ep z = M.ep k ∧ M.ep k ≠ M.ep j := by have := t k z; have := u z j; grind
    all_goals simp [Obj.rv, e, smul_sub]
    ring
  have lt {k j} (ne : E k j ≠ 0) : bad k j := by by_contra b; simp [E, b] at ne
  have row {k i} (b : bad k i) (j) : E k j * V j i = ∑ z, (if M.ep z = M.ep i then V k z else 0) * (U z j * V j i) := by
    by_cases e : M.ep j = M.ep i
    · simp only [E, of_apply, ite_eq_left (show bad k j by grind), e, Finset.sum_mul, mul_assoc]
    by_cases v : V j i = 0
    · simp [v]
    have := t j i v
    rw [show E k j = 0 by have := @lt k j; clear_value E; grind, zero_mul]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    obtain e | e : M.ep z ≠ M.ep i ∨ U z j = 0 := by have := u z j; clear_value E; grind
    all_goals simp [e]
  clear_value E
  refine ⟨V - E * V, ⟨fun {d v} => ?_, fun k i => sub_mem (c.walled k i) (sum_mem fun j _ => mul_mem (mem_walled (mem_polys (form k j))) (c.walled j i)), c.polys⟩,
    fun k i ne => by_contra fun far => ne ?_⟩
  · rw [c.mem, sub_mulVec, ← mulVec_mulVec]
    generalize V *ᵥ M.rv v = r
    have key (k) (m : ∀ j, bad k j → r j ∈ forms ι (d - deg j)) : (E *ᵥ r) k ∈ forms ι (d - deg k) :=
      sum_mem fun j _ => if z : E k j = 0 then by simp [z] else mul_mem_forms (form k j) (m j (lt z))
    refine ⟨fun m k => sub_mem (m k) (key k fun j _ => m j), fun m => ?_⟩
    by_contra! ex
    obtain ⟨k, no, min⟩ := Set.exists_min_image {k | r k ∉ forms ι (d - deg k)} (fun k => h (M.ep k)) (Set.toFinite _) ex
    exact no (by simpa using add_mem (m k) (key k fun j b => by_contra fun no => by have := min j no; have := b.2; omega))
  by_cases b : bad k i
  · rw [Matrix.sub_apply, mul_apply]
    simp only [row b]; rw [Finset.sum_comm]; simp only [← Finset.mul_sum, ← mul_apply, uv]; simp [one_apply]
  · rw [Matrix.sub_apply, mul_apply, show V k i = 0 by have := t k i; grind, Finset.sum_eq_zero fun j _ => mul_eq_zero.2 (by have := t j i; have := @lt k j; grind), sub_zero]

open Classical in
theorem HasTriangularCoords.cons (f : HasTriangularCoords M deg O) (s : C.Node) :
    HasTriangularCoords (M.cons s.aff) (fun x => deg x.2 + if O.Low s (step s.aff x.1 * M.ep x.2) then 0 else 1) O := by
  obtain ⟨V, c, t⟩ := f
  let γ (x : Bool × I) := root (((M.cons s.aff).ep x)⁻¹ • s.aff)
  refine Coords.hasTriangularCoords_of_height_lt (V := .of fun k i => V k.2 i.2 * (if O.Low s ((M.cons s.aff).ep k) then γ i + γ k else 1) / γ i) ⟨fun {d v} => ?_, fun k i => ?_, fun m i => ?_⟩
    (fun x => 2 * (O.h x + O.h (s.refl * x)) + if O.Low s x then 0 else 1) (fun h => ?_) ?_
  · let sum := (2 : ℂ) • (fun x => v (false, x)) - root s.aff • Obj.diff s.aff v
    have m : v ∈ (M.cons s.aff).L d ↔ sum ∈ M.L d ∧ Obj.diff s.aff v ∈ M.L (d - 1) := (Obj.mem_cons M).trans <| and_congr_left fun m => by
      rw [Submodule.sub_mem_iff_left _ (M.left (root_mem _) m), Submodule.smul_mem_iff _ two_ne_zero]
    rw [m, c.mem, c.mem, ← forall_and, Prod.forall, forall_comm]
    refine forall_congr' fun k => ?_
    have e (b) : ((Matrix.of fun k i => V k.2 i.2 * (if O.Low s ((M.cons s.aff).ep k) then γ i + γ k else 1) / γ i) *ᵥ (M.cons s.aff).rv v) (b, k) =
        if O.Low s (step s.aff b * M.ep k) then (V *ᵥ M.rv sum) k + γ (b, k) * (V *ᵥ M.rv (Obj.diff s.aff v)) k else (V *ᵥ M.rv (Obj.diff s.aff v)) k := by
      simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type_right, Finset.mul_sum, ← Finset.sum_add_distrib, Obj.cons_ep]
      generalize γ (b, k) = r
      split_ifs <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> have := root_ne_zero ((M.ep i)⁻¹ • s.aff) <;>
        simp [γ, sum, Obj.rv, mul_smul, smul_sub, two_smul] <;> field_simp <;> ring
    have key (b) (m : (V *ᵥ M.rv (Obj.diff s.aff v)) k ∈ forms ι (d - 1 - deg k)) :=
      Submodule.add_mem_iff_left (forms ι (d - deg k)) (x := (V *ᵥ M.rv sum) k) (mul_mem_forms (r := γ (b, k)) (root_mem _) m)
    simp only [e]
    by_cases l : O.Low s (M.ep k) <;> simp [l, show d - (deg k + 1) = d - 1 - deg k by ring] <;> grind
  · exact div_mem_walled (mul_mem (c.walled ..) (by split_ifs; exacts [mem_walled (mem_polys (add_mem (root_mem _) (root_mem _))), one_mem _])) _
  · obtain ⟨v, p, v', q, rfl⟩ := Obj.exists_up m
    exact add_mem (smul_mem_polys _ (c.polys p _)) (mul_mem (mem_polys (root_mem _)) (smul_mem_polys _ (c.polys q _)))
  · obtain e | ⟨l, rfl⟩ | e := h.coset s
    exacts [.inl e, .inr (by simp [l]; omega), .inr (by split_ifs <;> omega)]
  · rintro ⟨b, k⟩ ⟨b', i⟩ ne
    obtain e | ⟨l, e⟩ | e := (t k i (by rintro e; simp [e] at ne)).coset s
    · by_cases l : O.Low s (M.ep k) <;> cases b <;> cases b' <;> simp [γ, e, l, mul_smul, Node.refl] at ne ⊢ <;> omega
    · cases b <;> cases b' <;> simp [γ, e, l, mul_smul] at ne ⊢ <;> omega
    · right; cases b <;> cases b' <;> simp <;> split_ifs <;> grind

theorem HasTriangularCoords.same (f : HasTriangularCoords M deg O) {e} (h : Same N M e) {deg'} (k : ∀ x, deg' x = deg (e x)) : HasTriangularCoords N deg' O := by
  obtain ⟨V, c, t⟩ := f
  refine ⟨V.submatrix e e, ⟨fun {d v} => ?_, fun _ _ => c.walled .., fun m i => by simpa using c.polys (h.symm.mem.1 m) (e i)⟩,
    fun _ _ ne => by simpa [h.ep] using t _ _ ne⟩
  rw [h.symm.mem, c.mem, submatrix_mulVec_equiv, ← e.forall_congr_right]
  unfold Obj.rv; simp [k, Function.comp_def, h.symm.ep]

open Classical in
def Half.codim (O : Half C) : List C.Node → List Bool → ℤ
  | s :: w, b :: l => O.codim w l + if O.Low s (step s.aff b * walk w l) then 0 else 1
  | _, _ => 0

theorem triangularCoordinates_free (ep : I → C.AffWeyl) : HasTriangularCoords (.free ep deg) deg O :=
  ⟨1, ⟨Obj.mem_free.trans (forall_congr' fun k => by
      rw [one_mulVec]; exact ⟨smul_mem_forms _, fun m => by simpa [Obj.rv] using smul_mem_forms (ep k) m⟩),
    fun k i => by rw [one_apply]; split_ifs <;> simp, fun m i => mem_polys (Obj.mem_free.1 m i)⟩, fun k i ne => of_not_not (mt one_apply_ne ne) ▸ .refl⟩

theorem triangularCoordinates_word (O : Half C) : ∀ w : List C.Node, HasTriangularCoords (H w) (fun x => O.codim w x.1) O
  | [] => triangularCoordinates_free _
  | s :: w => ((triangularCoordinates_word O w).cons s).same (Same.word ..).symm fun x => by obtain ⟨x, rfl⟩ := Sub.cons.surjective x; rw [Equiv.symm_apply_apply, wordOf_endpoint]; rfl

end ArthurParameters.Satake
