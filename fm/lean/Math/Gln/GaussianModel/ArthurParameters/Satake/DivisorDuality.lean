import Gln.GaussianModel.ArthurParameters.Satake.Composition

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {a : C.Node → C.AffRoot} {s : C.Node} {u u' w : List C.Node} {l l' : List Bool} {i j d : ℤ}

@[simp] theorem walk_nil : walkOf a [] l = 1 := by simp [walkOf]

@[simp] theorem walk_cons (b) : walkOf a (s :: w) (b :: l) = step (a s) b * walkOf a w l := rfl

@[simp] theorem step_inv (a : C.AffRoot) (b) : (step a b)⁻¹ = step a b := by cases b <;> simp

@[simp] theorem euler_nil : euler ([] : List C.Node) [] = 1 := by simp [euler, sign, walls]

theorem euler_cons (b) : euler (s :: w) (b :: l) = step s.aff b • (root s.aff * euler w l) := by
  cases b <;> simp [euler, sign, walls, pow_succ] <;> ring

@[simp] theorem walls_ne_zero : ∀ (w : List C.Node) (l), walls w l ≠ 0
  | _ :: w, _ :: l => by simp [walls, smul_eq_zero_iff_eq, walls_ne_zero w l]
  | [], _ | _ :: _, [] => by simp [walls]

@[simp] theorem euler_ne_zero (w : List C.Node) (l) : euler w l ≠ 0 := by simp [euler, sign]

@[elab_as_elim] theorem Sub.induction {P : ∀ w : List C.Node, Sub w → Prop} (nil : P [] ⟨[], rfl⟩) (step : ∀ s w b x, P w x → P (s :: w) (.cons (b, x))) : ∀ w x, P w x
  | [], x => Subsingleton.elim _ x ▸ nil
  | s :: w, x => Sub.cons.apply_symm_apply x ▸ step s w _ _ (induction nil step w _)

theorem walk_append (x : Sub u) : walk (u ++ w) (x.1 ++ l) = walk u x.1 * walk w l := by
  induction u, x using Sub.induction <;> simp_all [mul_assoc]

@[simp] theorem walk_left (x : Sub u) : walk u (x.1 ++ l) = walk u x.1 := by simpa using walk_append (w := []) (l := l) x

theorem euler_append (x : Sub u) : euler (u ++ w) (x.1 ++ l) = euler u x.1 * walk u x.1 • euler w l := by
  induction u, x using Sub.induction <;> simp_all [euler_cons, mul_assoc, mul_smul]

@[simp] theorem walk_reverse (x : Sub u) : walk u.reverse x.1.reverse = (walk u x.1)⁻¹ := by
  induction u, x using Sub.induction with
  | nil => simp
  | step s w b x ih => simpa [ih] using walk_append (w := [s]) (l := [b]) x.reverse

theorem euler_reverse (x : Sub u) : euler u.reverse x.1.reverse = (walk u x.1)⁻¹ • walls u x.1 := by
  induction u, x using Sub.induction with
  | nil => simp [walls]
  | step s w b x ih =>
    have := euler_append (w := [s]) (l := [b]) x.reverse
    cases b <;> simpa [ih, euler_cons, walls, mul_smul, mul_comm] using this

theorem sign_eq (x : Sub u) : sign x.1 = (-1) ^ (walk u x.1).length := by
  induction u, x using Sub.induction with
  | nil => simp [sign]
  | step s w b x ih =>
    rw [← AffWeyl.length_inv] at ih ⊢
    cases b <;> simp [sign, pow_succ, -AffWeyl.length_inv] at ih ⊢ <;> rw [ih]
    by_cases p : ((walk w x.1)⁻¹ • s.aff).Pos
    exacts [by simp [AffWeyl.length_up p, pow_succ], by simp [← AffWeyl.length_down p, pow_succ]]

theorem Sub.sum_cons {X : Type} [AddCommMonoid X] (f : Sub (s :: w) → X) : ∑ x, f x = ∑ x, f (.cons (false, x)) + ∑ x, f (.cons (true, x)) := by
  simp [← Sub.cons.sum_comp f, Fintype.sum_prod_type, add_comm]

@[simp] theorem Sub.of_append (x : Sub u) : Sub.of u (x.1 ++ l) = x := Sub.ext (List.takeD_left' x.2)

def divisor : List C.Node → ℕ → List Bool → Frac ι
  | s :: _, 0, b :: _ => bif b then 0 else root s.aff
  | s :: w, j + 1, b :: l => step s.aff b • divisor w j l
  | _, _, _ => 0

theorem divisor_eq (x : Sub w) (j : ℕ) (lt : j < w.length) :
    divisor w j x.1 = (bif x.1.getD j false then 0 else root (walk (w.take j) x.1 • w[j].aff)) ∧
      walk (w.take (j + 1)) x.1 = walk (w.take j) x.1 * step w[j].aff (x.1.getD j false) := by
  induction w, x using Sub.induction generalizing j with
  | nil => simp at lt
  | step s w b x ih =>
    obtain _ | j := j
    · simp [divisor]
    simp [divisor, ih j (by simpa using lt), mul_assoc, mul_smul, Bool.apply_cond (step s.aff b • ·)]

theorem mem_cons {v} : v ∈ (wordOf a (s :: w)).L d ↔
    (fun x => v (.cons (false, x))) ∈ (wordOf a w).L d ∧ Obj.diff (a s) (fun x => v (.cons x)) ∈ (wordOf a w).L (d - 1) := .rfl

theorem word_forms : ∀ {w : List C.Node} {d v}, v ∈ (wordOf a w).L d → ∀ x, v x ∈ forms ι d
  | [], _, _, m, x => by simpa using Obj.mem_free.1 m x
  | _ :: w, _, _, m, x => by
    obtain ⟨x, rfl⟩ := Sub.cons.surjective x
    obtain ⟨v, p, v', q, e⟩ := Obj.exists_up ((Same.word ..).mem.1 m)
    rw [congrFun e x]
    exact add_mem (smul_mem_forms _ (word_forms p _)) (mul_mem_forms (root_mem _) (smul_mem_forms _ (word_forms q _)))

theorem const_mem_word {r} (h : r ∈ forms ι d) : ∀ w : List C.Node, (fun _ => r) ∈ (wordOf a w).L d := by
  suffices ∀ w : List C.Node, 1 ∈ (wordOf a w).L 0 from fun w => Obj.congr (Obj.left' _ h (this w)) (by simp)
  intro w
  induction w with
  | nil => exact Obj.mem_free.2 fun _ => one_mem_forms
  | cons s w ih => exact (Same.word ..).mem.2 (Obj.congr (Obj.up_mem _ ih) (by simp))

theorem mul_mem_word {v z} (p : v ∈ (wordOf a w).L i) (q : z ∈ (wordOf a w).L j) (e : i + j = d := by omega) : v * z ∈ (wordOf a w).L d := by
  induction w generalizing i j d with
  | nil => exact Obj.mem_free.2 fun x => mul_mem_forms (word_forms p x) (word_forms q x) (by simpa)
  | cons s w ih =>
    rw [mem_cons] at p q ⊢
    exact ⟨ih p.1 q.1 e, Obj.congr (i := d - 1) (sub_mem (add_mem (ih p.1 q.2 (by omega)) (ih p.2 q.1 (by omega))) (Obj.left _ (root_mem (a s)) (ih p.2 q.2 rfl))) fun x => by
      have := root_ne_zero (a s); simp; field_simp; ring⟩

theorem divisor_mem : ∀ (w : List C.Node) (j), (fun x : Sub w => divisor w j x.1) ∈ (H w).L 1
  | [], _ => Obj.congr (i := 1) (zero_mem _) (by simp [divisor])
  | s :: w, 0 => mem_cons.2 ⟨const_mem_word (root_mem _) w, Obj.congr (const_mem_word one_mem_forms w) (by simp [divisor])⟩
  | _ :: w, j + 1 => (Same.word ..).mem.2 (Obj.up_mem _ (divisor_mem w j))

theorem word_induction {P : ℤ → (Sub w → Frac ι) → Prop} {v} (m : v ∈ (H w).L d) (one : P 0 1) (add : ∀ d v z, P d v → P d z → P d (v + z))
    (left : ∀ i j r v, r ∈ forms ι i → P j v → P (i + j) (r • v)) (mul : ∀ d j v, P d v → P (d + 1) fun x => divisor w j x.1 * v x) : P d v := by
  induction w generalizing d with
  | nil => convert left _ _ _ _ (word_forms m default) one <;> simp [funext_iff, Unique.forall_iff]
  | cons s w ih =>
    have key {d v} (m : v ∈ (H w).L d) := ih (P := fun d v => P d fun x => Obj.up s.aff v (Sub.cons.symm x)) m (by convert one; simp)
      (fun _ _ _ p q => by convert add _ _ _ p q; simp) (fun i j r v m p => by
        convert add _ _ _ (left _ _ _ _ (smul_mem_forms s.refl m) p) (show i - 1 + j + 1 = i + j by ring |>.subst (motive := (P · _)) (mul _ 0 _ (left _ _ _ _ (diff_mem_forms s.aff m) p))) with x
        obtain ⟨⟨_ | _, x⟩, rfl⟩ := Sub.cons.surjective x <;> simp [divisor]
        have := root_ne_zero s.aff; field_simp; ring) fun d j v p => by
        convert mul _ (j + 1) _ p with x; obtain ⟨x, rfl⟩ := Sub.cons.surjective x; simp [divisor]
    rw [mem_cons] at m
    convert add _ _ _ (key (sub_mem m.1 (Obj.left _ (root_mem s.aff) m.2))) (sub_add_cancel d 1 ▸ mul _ 0 _ (key m.2))
    ext x; obtain ⟨⟨_ | _, x⟩, rfl⟩ := Sub.cons.surjective x <;> simp [divisor, mul_div_cancel₀, -map_sub]

theorem cocycle_mem {l : C.AffWeyl → Frac ι} (mul : ∀ x y, l (x * y) = l x + x • l y) (mem : ∀ x, l x ∈ forms ι 1) :
    ∀ (w : List C.Node) (j : ℕ), (fun x : Sub w => l (walk (w.take j) x.1)) ∈ (H w).L 1
  | [], _ | _ :: _, 0 => by simpa using const_mem_word (mem 1) _
  | s :: w, j + 1 => (Same.word ..).mem.2 <| by
    have one : l 1 = 0 := by simpa using mul 1 1
    have neg : s.refl • l s.refl = -l s.refl := eq_neg_of_add_eq_zero_right (by simp [← mul, one])
    refine Obj.congr (add_mem (a := fun x => l (step s.aff x.1)) ((Obj.mem_cons _).2 ⟨const_mem_word (mem _) w, ?_⟩) (Obj.up_mem _ (cocycle_mem mul mem w j))) (by simp [mul])
    exact Obj.congr (const_mem_word (Submodule.smul_mem _ (2⁻¹ : ℂ) (diff_mem_forms s.aff (mem s.refl))) w) fun x => by simp [one, neg, add_div]; module

@[simps -isSimp] def integral (w : List C.Node) : (Sub w → Frac ι) →ₗ[Frac ι] Frac ι :=
  ⟨⟨fun v => ∑ x, v x / euler w x.1, by simp [add_div, Finset.sum_add_distrib]⟩, by simp [Finset.mul_sum, mul_div_assoc]⟩

@[simp] theorem integral_nil (v) : integral ([] : List C.Node) v = v default := by simp [integral_apply, show (default : Sub ([] : List C.Node)).1 = [] from rfl]

theorem integral_cons (v) : integral (s :: w) v = (integral w (fun x => v (.cons (false, x))) - s.refl • integral w fun x => v (.cons (false, x))) / root s.aff -
    s.refl • integral w (Obj.diff s.aff fun x => v (.cons x)) := by
  simp only [integral_apply, Sub.sum_cons, Finset.smul_sum, ← Finset.sum_sub_distrib, div_eq_mul_inv _ (root _), Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [euler_cons, smul_sub]; ring

theorem integral_mem {v} (m : v ∈ (H w).L d) : integral w v ∈ forms ι (d - w.length) := by
  induction w generalizing d with
  | nil => simpa using word_forms m default
  | cons s w ih =>
    rw [integral_cons, List.length_cons, Nat.cast_succ, ← sub_sub]
    exact sub_mem (diff_mem_forms _ (ih (mem_cons.1 m).1)) (sub_right_comm d 1 _ ▸ smul_mem_forms _ (ih (mem_cons.1 m).2))

theorem mem_of_integral {v} (h : ∀ j, ∀ z ∈ (H w).L j, integral w (v * z) ∈ forms ι (d + j - w.length)) : v ∈ (H w).L d := by
  induction w generalizing d with
  | nil => exact Obj.mem_free.2 (by simpa [Unique.forall_iff] using h 0 _ (const_mem_word one_mem_forms _))
  | cons s w ih =>
    have up {j z} (m : z ∈ (H w).L j) := (Same.word _ s w).symm.mem.1 (Obj.up_mem s.aff m)
    have stay : (fun x => v (.cons (false, x))) ∈ (H w).L d := ih fun j z m => by
      convert h _ _ (mul_mem_word (divisor_mem _ 0) (up m) rfl) using 2
      · simp; ring
      simp [integral_apply, Sub.sum_cons, divisor, euler_cons, mul_left_comm _ (root _), mul_div_mul_left]
    refine mem_cons.2 ⟨stay, ih fun j z m => ?_⟩
    have p := h _ _ (up m)
    rw [integral_cons, List.length_cons, Nat.cast_succ, ← sub_sub, Submodule.sub_mem_iff_right _ (diff_mem_forms _ (integral_mem
      (Obj.congr (mul_mem_word stay m rfl) (by simp))))] at p
    convert smul_mem_forms s.refl p using 2
    · ring
    rw [refl_refl]; congr 1; ext; simp; ring

theorem integral_flip {A : Mat u u'} (h : Keeps (H u) (H u') A) (v z) : integral u (flip A *ᵥ v * z) = integral u' (v * A *ᵥ z) := by
  simp only [integral_apply, Pi.mul_apply, mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, flip, of_apply]
  rw [Finset.sum_comm]; congr! 2 with y _ x
  by_cases e : A y x = 0
  · simp [e]
  have := h y x e
  simp only [wordOf_endpoint] at this
  simp only [euler, sign_eq, walk, this]
  have := walls_ne_zero u x.1; field_simp

theorem IsHom.flip {A : Mat u u'} (h : IsHom (H u) (H u') d A) : IsHom (H u') (H u) (d + u.length - u'.length) (flip A) :=
  ⟨fun x y ne => (h.ep y x (by simpa [Satake.flip] using ne)).symm, fun m => mem_of_integral fun j z k => by
    rw [integral_flip h.keeps]; convert integral_mem (mul_mem_word m (h.maps k) rfl) using 2; ring⟩

@[simp] theorem flip_flip (A : Mat u u') : flip (flip A) = A := by ext; simp [flip]

@[simp] theorem flip_one : flip (1 : Mat u u) = 1 := by ext x y; by_cases e : x = y <;> simp [flip, one_apply, e, eq_comm (a := y)]

theorem flip_smul (c : ℂ) (A : Mat u u') : flip (c • A) = c • flip A := by ext; simp [flip, smul_div_assoc]

theorem flip_mul (B : Mat u' w) (A : Mat u u') : flip (B * A) = flip A * flip B := by
  ext x z; simp only [flip, of_apply, mul_apply, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by have := walls_ne_zero u' y.1; field_simp

def mirror : (Sub u → Frac ι) ≃ (Sub u.reverse → Frac ι) where
  toFun v x := walk u.reverse x.1 • v (Sub.reverse.symm x)
  invFun v x := walk u x.1 • v x.reverse
  left_inv v := by ext; simp
  right_inv v := funext (Sub.reverse.surjective.forall.2 (by simp))

@[simp] theorem mirror_apply (v) (x : Sub u) : mirror v x.reverse = (walk u x.1)⁻¹ • v x := by simp [mirror]

theorem mirror_mem {v} : mirror v ∈ (H u.reverse).L d ↔ v ∈ (H u).L d := by
  have key {u w : List C.Node} {d v z} (e : w = u.reverse) (m : v ∈ (H u).L d) (h : ∀ x y, y.1 = x.1.reverse → z y = (walk u x.1)⁻¹ • v x) : z ∈ (H w).L d := by
    induction u generalizing w d with
    | nil => subst e; exact Obj.congr m fun x => by simp [h x x (by rw [List.eq_nil_of_length_eq_zero x.2]; rfl)]
    | cons s u ih =>
      obtain rfl := e.trans List.reverse_cons
      obtain ⟨a, p, b, q, e⟩ := Obj.exists_up ((Same.word ..).mem.1 m)
      have k {d a} (p : a ∈ (H u).L d) := Obj.pair_mem (d := d) (ih (z := mirror a) rfl p fun x y e => by rw [show y = x.reverse from Sub.ext e, mirror_apply])
        (const_mem_word (a := Node.aff) one_mem_forms [s])
      refine (Same.append ..).mem.2 (Obj.congr (add_mem (k p) (Obj.right _ (root_mem s.aff) (k q))) fun ⟨x, y⟩ => ?_)
      obtain ⟨x, rfl⟩ := Sub.reverse.surjective x
      obtain ⟨c, y'⟩ := List.length_eq_one_iff.1 y.2
      rw [h (.cons (c, x)) _ (by simp [y']), congrFun e (c, x)]
      cases c <;> simp [Obj.pair, wordOf_endpoint, y', mul_smul]
  exact ⟨fun m => key (by simp) m fun x y e => by simp [show x = y.reverse from Sub.ext (by simp [e])],
    fun m => key rfl m fun x y e => by rw [show y = x.reverse from Sub.ext e, mirror_apply]⟩

@[simp] theorem dual_apply (A : Mat u u') (x y) : dual A (.reverse x) (.reverse y) = (walk u x.1)⁻¹ • flip A x y := by simp [dual]

theorem dual_mirror {A : Mat u u'} (h : Keeps (H u) (H u') A) (v) : dual A *ᵥ mirror v = mirror (flip A *ᵥ v) := by
  refine funext (Sub.reverse.surjective.forall.2 fun x => ?_)
  simp only [mulVec, dotProduct, mirror_apply, Finset.smul_sum]
  refine (Fintype.sum_equiv Sub.reverse _ _ fun y => ?_).symm
  by_cases e : A y x = 0
  · simp [flip, e]
  simp [show walk u' y.1 = walk u x.1 by simpa [wordOf_endpoint] using h y x e]

theorem IsHom.dual {A : Mat u u'} (h : IsHom (H u) (H u') d A) : IsHom (H u'.reverse) (H u.reverse) (d + u.length - u'.length) (dual A) where
  ep := Sub.reverse.surjective.forall.2 fun x => Sub.reverse.surjective.forall.2 fun y ne => by
    simpa [wordOf_endpoint] using h.flip.ep x y (right_ne_zero_of_smul (dual_apply A x y ▸ ne))
  maps {_ v} m := by obtain ⟨v, rfl⟩ := mirror.surjective v; rw [dual_mirror h.keeps]; exact mirror_mem.2 (h.flip.maps (mirror_mem.1 m))

theorem dual_mul {A : Mat u u'} {B : Mat u' w} (q : Keeps (H u') (H w) B) (p : Keeps (H u) (H u') A) : dual (B * A) = dual A * dual B :=
  ext_iff_mulVec.2 (mirror.surjective.forall.2 fun v => by simp only [← mulVec_mulVec, dual_mirror p, dual_mirror q, dual_mirror (q.mul p), flip_mul])

theorem dual_smul (c : ℂ) (A : Mat u u') : dual (c • A) = c • dual A := by ext; simp [dual, flip_smul]

theorem IsHom.exists_dual {B} (h : IsHom (H u'.reverse) (H u.reverse) d B) : ∃ A, IsHom (H u) (H u') (d + u'.length - u.length) A ∧ Satake.dual A = B := by
  let A : Mat u' u := .of fun x y => walk u x.1 • B x.reverse y.reverse
  have k : Keeps (H u') (H u) A := fun x y ne => by simpa [wordOf_endpoint] using h.ep x.reverse y.reverse (right_ne_zero_of_smul (a := walk u x.1) ne)
  have e : Satake.dual (Satake.flip A) = B := Matrix.ext (by simp only [Sub.reverse.surjective.forall]; simp [A])
  refine ⟨_, IsHom.flip ⟨k, fun m => mirror_mem.1 ?_⟩, e⟩
  rw [← flip_flip A, ← dual_mirror fun y x ne => (k x y (by simpa [Satake.flip] using ne)).symm, e]
  exact h.maps (mirror_mem.2 m)

@[simp] theorem bend_apply_append_reverse (A : Mat u u') (y x) : correspondenceCycle A _ (.append (y, .reverse x)) = A y x * walls u x.1 := by simp [correspondenceCycle]

theorem integral_bend_mul_eq_sum {A : Mat u u'} (h : Keeps (H u) (H u') A) (v) :
    integral _ (correspondenceCycle A _ * v) = ∑ y, ∑ x, A y x * v (.append (y, .reverse x)) / euler u' y.1 := by
  rw [integral_apply, ← Sub.append.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => (Fintype.sum_equiv Sub.reverse _ _ fun x => ?_).symm
  by_cases e : A y x = 0
  · simp [e]
  simp [euler_append, euler_reverse, show walk u' y.1 = walk u x.1 by simpa [wordOf_endpoint] using h y x e]
  have := walls_ne_zero u x.1; field_simp

theorem bend_mem_iff_isHom {A : Mat u u'} (h : Keeps (H u) (H u') A) (e : w = u' ++ u.reverse) : correspondenceCycle A w ∈ (H w).L (u.length + d) ↔ IsHom (H u) (H u') d A := by
  subst e
  have key (v z) : integral _ (correspondenceCycle A _ * fun x => (H u').pair v (mirror z) (Sub.append.symm x)) = integral u' (A *ᵥ z * v) := by
    simp only [integral_bend_mul_eq_sum h]
    simp only [integral_apply, Pi.mul_apply, mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul]
    congr! 3 with y _ x
    have := h.swap (· • (walk u x.1)⁻¹ • z x) y x
    simp [Obj.pair, wordOf_endpoint, -mul_eq_mul_left_iff] at this ⊢; linear_combination v y * this
  refine ⟨fun m => ⟨h, fun {i z} p => mem_of_integral fun j v q => ?_⟩, fun k => mem_of_integral fun j z m => ?_⟩
  · convert integral_mem (mul_mem_word m ((Same.append ..).symm.mem.1 (Obj.pair_mem q (mirror_mem.2 p) rfl)) rfl) using 2
    exacts [by simp; ring, (key ..).symm]
  · have := Obj.of_pair ((integral _).restrictScalars ℂ ∘ₗ .mulLeft ℂ (correspondenceCycle A _) ∘ₗ .funLeft ℂ _ Sub.append.symm) (forms ι (u.length + d + j - (u' ++ u.reverse).length))
      ((Same.append ..).mem.1 m) fun {_ _ v z} _ p q => by
        obtain ⟨z, rfl⟩ := mirror.surjective z
        convert integral_mem (mul_mem_word (k.maps (mirror_mem.1 q)) p rfl) using 2
        exacts [by simp; omega, key ..]
    convert this; exact congrArg (integral _) (by ext; simp)

theorem Keeps.walk_eq_one_of_correspondenceCycle_ne_zero {A : Mat u u'} (h : Keeps (H u) (H u') A) (e : w = u' ++ u.reverse) (x) (ne : correspondenceCycle A w x ≠ 0) : walk w x.1 = 1 := by
  subst e
  obtain ⟨⟨y, x⟩, rfl⟩ := Sub.append.surjective x
  obtain ⟨x, rfl⟩ := Sub.reverse.surjective x
  simpa [walk_append, wordOf_endpoint, mul_inv_eq_one] using h y x (by simpa using ne)

theorem exists_isHom_correspondenceCycle_eq (e : w = u' ++ u.reverse) {v} (m : v ∈ (H w).L (u.length + d)) (h : ∀ x, v x ≠ 0 → walk w x.1 = 1) :
    ∃ A, IsHom (H u) (H u') d A ∧ correspondenceCycle A w = v := by
  subst e
  let A : Mat u u' := .of fun y x => v (.append (y, x.reverse)) / walls u x.1
  have e : correspondenceCycle A _ = v := funext (Sub.append.surjective.forall.2 (Prod.forall.2 fun y => Sub.reverse.surjective.forall.2 (by simp [A])))
  exact ⟨A, (bend_mem_iff_isHom (fun y x ne => by simpa [walk_append, wordOf_endpoint, mul_inv_eq_one] using h _ (div_ne_zero_iff.1 ne).1) rfl).1 (e ▸ m), e⟩

theorem integral_bend_mul_bend_eq_supertrace {A : Mat u u'} (h : Keeps (H u) (H u') A) (B : Mat u u') (e : w = u' ++ u.reverse) :
    integral w (correspondenceCycle A w * correspondenceCycle B w) = ∑ y, (sign y.1 : Frac ι) * (A * flip B) y y := by
  subst e
  simp only [integral_bend_mul_eq_sum h, mul_apply, Finset.mul_sum]; congr! 2 with y _ x
  obtain e | e := neg_one_pow_eq_or ℤ (y.1.count true) <;> simp [euler, sign, e, flip] <;> ring

end ArthurParameters.Satake
