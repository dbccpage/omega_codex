import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.Adjoint

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open Matrix Cartan Satake
open Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {d m n : ℤ} {u u' D D' : List C.Node} {s : C.Node} {v : Sub u → Frac ι}
  {A : Mat u u'} {e : Mat u u} {e' : Mat u' u'} {y : C.AffWeyl}

theorem shorter {x y : C.AffWeyl} (h : bruhat.ReflectionOrder x y) : y = x ∨ y.length < x.length := h.lt.imp .symm (by simp [bruhat])

theorem Deg.ep (h : Deg n A) {i j} (ne : A i j ≠ 0) : (H u').ep i = (H u).ep j := let ⟨_, h, _⟩ := h; h.ep i j ne

theorem one_mem_word (u : List C.Node) : 1 ∈ (H u).L 0 := const_mem_word one_mem_forms u

inductive Reduced : C.AffWeyl → List C.Node → Prop
  | nil : Reduced 1 []
  | cons {s : C.Node} {y : C.AffWeyl} {D : List C.Node} : birkhoff.Low s y → Reduced y D → Reduced (s.refl * y) (s :: D)

theorem top_cons : top (s :: u) = .cons (true, top u) := rfl

theorem exists_low (ne : y ≠ 1) : ∃ (s : C.Node) (x : _), birkhoff.Low s x ∧ y = s.refl * x :=
  let ⟨s, h⟩ := AffWeyl.exists_descent (inv_ne_one.2 ne); ⟨s, _, birkhoff.low_mul.2 h, by simp⟩

namespace Reduced
variable (h : Reduced y D)
include h

theorem prod : (D.map Node.refl).prod = y := by induction h <;> simp [*]

theorem length : D.length = y.length := by
  induction h with
  | nil => simp
  | cons l _ ih => simp [(cell_up l).2, ih]

theorem walls_top : walls D (top D).1 = cell y := by
  induction h with
  | nil => simp [walls, cell_one]
  | cons l _ ih => simp [top_cons, walls, (cell_up l).1, ih]

theorem le : ∀ x, bruhat.ReflectionOrder y ((H D).ep x) := by
  induction h with
  | nil => exact fun _ => .refl
  | cons l _ ih =>
    have l := bruhat.low_mul.2 (not_not.2 l)
    exact forall_cons.2 fun b x => (l.le_step b).2 (l.le.trans (by rw [refl_mul_refl]; exact ih x))

theorem endpoint_eq_iff_top : ∀ x, (H D).ep x = y ↔ x = top D := by
  induction h with
  | nil => exact fun _ => iff_of_true rfl (Subsingleton.elim ..)
  | cons l h ih =>
    refine forall_cons.2 fun b x => ?_
    cases b <;> simp [top_cons, ih]
    have := shorter (h.le x); have := (cell_up l).2; grind only

theorem ep_top_eq : (H D).ep (top D) = y := (h.endpoint_eq_iff_top _).2 rfl

theorem length_le (x) : ((H D).ep x).length ≤ y.length := by have := shorter (h.le x); grind only

theorem mul_top (k : Reduced y D') {B : Mat D D'} (p : Deg n B) (A : Mat D' u) (i) : (A * B) i (top D) = A i (top D') * B (top D') (top D) :=
  Fintype.sum_eq_single _ fun x ne => mul_eq_zero_of_right _ (by_contra fun z => ne ((k.endpoint_eq_iff_top x).1 ((p.ep z).trans h.ep_top_eq)))

theorem mulVec_one {A : Mat D u} (p : Deg n A) {i} (e : (H u).ep i = y) : (A *ᵥ 1) i = A i (top D) :=
  (Fintype.sum_eq_single _ fun x ne => mul_eq_zero_of_left (by_contra fun z => ne ((h.endpoint_eq_iff_top x).1 ((p.ep z).symm.trans e))) _).trans (mul_one _)

theorem exists_column (m : v ∈ (H u).L d) (supp : ∀ i, v i ≠ 0 → (H u).ep i = y) :
    ∃ A : Mat D u, Deg (2 * d - u.length - y.length) A ∧ ∀ i, A i (top D) = v i / cell y := by
  have int {j z} (p : z ∈ (H u).L j) : ∑ i, v i / walls u i.1 * z i ∈ forms ι (j + (d - u.length)) := by
    convert zsmul_mem (integral_mem (mul_mem_word m p rfl)) ((-1) ^ y.length) using 2
    · ring
    rw [integral_apply, Finset.smul_sum]; congr! 1 with i
    by_cases e : v i = 0
    · simp [e]
    have := supp i e; rw [wordOf_endpoint] at this
    obtain e | e := y.length.even_or_odd <;> simp [euler, sign_eq, this, e.neg_one_pow] <;> ring
  obtain ⟨B, q, e⟩ := Onto.exists_lift (M := H D) (N := .free (fun _ : Unit => y) 0) (π := .of fun _ => Pi.single (top D) 1)
    (φ := .of fun _ i => v i / walls u i.1) (d := d - u.length)
    (fun y d z m k => ⟨fun _ => z (), const_mem_word (by simpa using Obj.mem_free.1 m ()) D, fun ε ne => (k () ne).trans (h.le ε), by simp [mulVec]⟩)
    ⟨by simp +contextual [Pi.single_apply, h.ep_top_eq], fun m => Obj.mem_free.2 (by simpa [mulVec] using word_forms m (top D))⟩ (triangularCoordinates_word ..) (triangularCoordinates_free _)
    ⟨fun _ i ne => (supp i (by simpa using ne)).symm, fun m => Obj.mem_free.2 (by simpa [mulVec, dotProduct] using int m)⟩
  have := h.length
  refine ⟨_, q.flip.toDeg, fun i => ?_⟩
  simp [Satake.flip, h.walls_top, show B (top D) i = v i / walls u i.1 by simpa [mul_apply, Pi.single_apply] using congr($e () i)]

end Reduced

def cut (y : C.AffWeyl) (v : Sub u → Frac ι) (i : Sub u) : Frac ι := if (H u).ep i = y then cell y * v i else 0

theorem cut_mem (m : v ∈ (H u).L d) (le : ∀ i, v i ≠ 0 → ((H u).ep i).length ≤ y.length) : cut y v ∈ (H u).L (d + y.length) := by
  obtain ⟨z, m, p, q⟩ := (triangularCoordinates_word bruhat u).exists_lead (y := y) m fun i ne k => (shorter k).elim .symm fun lt => (lt.not_ge (le i ne)).elim
  exact Obj.congr ((triangularCoordinates_word bruhat u).cell_mem m p) (by simp +contextual [cut, q])

theorem Deg.mulVec_cut (p : Deg n A) (v) : A *ᵥ cut y v = cut y (A *ᵥ v) := by
  obtain ⟨_, p, -⟩ := p
  ext i; simp only [cut, ← ite_zero_mul, mulVec, dotProduct]; rw [Finset.mul_sum]; congr! 1 with j
  linear_combination -v j * p.keeps.swap (fun x => if x = y then cell y else 0) i j

theorem Reduced.exists_top (h : Reduced y D) (k : Reduced y D') : ∃ A : Mat D D', Deg 0 A ∧ A (top D') (top D) = 1 := by
  obtain ⟨A, p, e⟩ := h.exists_column (cut_mem (one_mem_word D') fun i _ => k.length_le i) fun _ ne => (ite_ne_right_iff.1 ne).1
  exact ⟨A, by convert p; have := k.length; omega, by simp [e, cut, k.ep_top_eq, (cell_mem y).2]⟩

def Gap (e : Mat u u) (y : C.AffWeyl) (n : ℤ) : Prop :=
  ∀ d, ∀ v ∈ (H u).L d, (∀ i, v i ≠ 0 → (H u).ep i = y) → e *ᵥ v = v → 2 * d < n + u.length + y.length → v = 0

namespace Gap

theorem mono (h : Gap e y n) (le : m ≤ n := by omega) : Gap e y m := fun d v p q f _ => h d v p q f (by omega)

theorem of_mul {f : Mat u u} (h : Gap e y n) (k : e * f = f) : Gap f y n := fun d v p q f => h d v p q (by rw [← f, mulVec_mulVec, k])

theorem of_ne (h : ∀ i, (H u).ep i ≠ y) : Gap e y n := fun _ _ _ q _ _ => funext fun i => by_contra fun ne => h i (q i ne)

theorem eq_zero (h : Gap e y n) (p : IsProj e) (m : v ∈ (H u).L d) (q : ∀ i, v i ≠ 0 → (H u).ep i = y) (lt : 2 * d < n + u.length + y.length) : e *ᵥ v = 0 :=
  h d _ (p.hom.mem m) (fun _ ne => let ⟨j, a, b⟩ := exists_ne_of_mulVec ne; (p.deg.ep a).trans (q j b)) (by rw [mulVec_mulVec, p.idem]) lt

protected theorem wh (l : birkhoff.Low s y) (p : Gap e y (n - 1)) (q : Gap e (s.refl * y) n) : Gap (wh s e) y n ∧ Gap (wh s e) (s.refl * y) (n - 1) := by
  have up := (cell_up l).2
  have key (b d) (v) (m : v ∈ (H (s :: u)).L d) (supp : ∀ i, v i ≠ 0 → (H (s :: u)).ep i = step s.aff b * y) (f : wh s e *ᵥ v = v)
      (lt : 2 * d ≤ n + u.length + y.length) : v = 0 := by
    let z (b x) := step s.aff b • v (.cons (b, x))
    have fix (b) : e *ᵥ z b = z b := by
      ext x; simp only [z]; rw [← congrFun f (.cons (b, x))]; cases b <;> simp [mulVec, dotProduct, Sub.sum_cons, Finset.smul_sum]
    obtain ⟨m, m'⟩ := mem_cons.1 m
    have high : z (!b) = 0 := q d _ (by cases b; exacts [Obj.congr (i := d) (sub_mem m (Obj.left _ (root_mem s.aff) m')) (by simp [z, mul_div_cancel₀]), Obj.congr m (by simp [z])])
      (fun x ne => by have := supp _ (right_ne_zero_of_smul ne); cases b <;> simp at this <;> simp [← this]) (fix _) (by omega)
    have h (x) : v (.cons (!b, x)) = 0 := by simpa [z, smul_eq_zero_iff_eq] using congrFun high x
    have low := p (d - 1) ((root s.aff)⁻¹ • z b) (by
        cases b <;> simp at h
        exacts [Obj.congr m' (by simp [z, h, inv_mul_eq_div]), Obj.congr (neg_mem m') (by simp [z, h, inv_mul_eq_div, neg_div])])
      (fun x ne => by simpa using supp _ (right_ne_zero_of_smul (right_ne_zero_of_mul ne))) (by rw [mulVec_smul, fix]) (by omega)
    have h' (x) : v (.cons (b, x)) = 0 := by simpa [z, smul_eq_zero_iff_eq] using congrFun low x
    exact funext (forall_cons.2 fun c => (c.eq_or_eq_not b).elim (· ▸ h') (· ▸ h))
  exact ⟨fun d v m a b lt => key false d v m (by simpa) b (by simp at lt; omega), fun d v m a b lt => key true d v m a b (by rw [up] at lt; simp at lt; omega)⟩

theorem lead (h : Gap e y n) (p : Deg 0 e) (m : v ∈ (H u).L d) (f : e *ᵥ v = v) (le : ∀ i, v i ≠ 0 → ((H u).ep i).length ≤ y.length) {i}
    (k : (H u).ep i = y) (ne : v i ≠ 0) : n + u.length ≤ 2 * d + y.length := by_contra fun lt => by
  simpa [cut, k, ne, (cell_mem y).2] using congrFun (h _ _ (cut_mem m le) (fun _ ne => (ite_ne_right_iff.1 ne).1) (by rw [p.mulVec_cut, f]) (by omega)) i

theorem exists_integral (h : Gap e y 0) (p : IsProj e) (m : v ∈ (H u).L d) (f : e *ᵥ v = v) (le : ∀ i, v i ≠ 0 → ((H u).ep i).length ≤ y.length) {i}
    (k : (H u).ep i = y) (ne : v i ≠ 0) (deg : u.length = 2 * d + y.length) : ∃ z ∈ (H u).L (u.length - d), integral u (z * v) ≠ 0 := by
  let S := stalks u
  have sum : cut y v = ∑ j : Sub u with walk u j.1 = y, integral u (S.P j * cut y v) • S.c j := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, integral_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    trans ∑ x', (∑ j : Sub u with walk u j.1 = walk u x'.1, S.P j x' * S.c j x) * (cut y v x' / euler u x'.1)
    · simp [S.sum, mul_div_cancel₀]
    congr! 1 with x'
    by_cases e : walk u x'.1 = y
    · simp only [e, Finset.sum_mul, Pi.mul_apply]; congr! 1; ring
    · simp [cut, wordOf_endpoint, e]
  have : e *ᵥ cut y v ≠ 0 := fun z => by simpa [p.deg.mulVec_cut, f, cut, k, ne, (cell_mem y).2] using congrFun z i
  rw [sum, mulVec_sum] at this
  obtain ⟨j, mem, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  rw [mulVec_smul, smul_ne_zero_iff] at ne
  have a := mt (h.eq_zero p (S.c_mem j) fun x ne => by rw [wordOf_endpoint]; exact (S.supp j x ne).trans (by simpa using mem)) ne.2
  have b := mt (forms_le (integral_mem (mul_mem_word (S.P_mem j) (cut_mem m le) rfl))).1 ne.1
  obtain ⟨z, mz, above, eq⟩ := exists_cell_mul y (S.P_mem j)
  refine ⟨z, Obj.congr mz fun _ => rfl, ?_⟩
  convert ne.1 using 2; ext x
  by_cases e : (H u).ep x = y <;> simp [cut, e, eq]
  · ring
  by_contra! n; exact (above x n.1).lt.elim (Ne.symm e) (by simpa [birkhoff] using le x n.2)

end Gap

theorem Maps.exists_bound (h : Maps e e' n A) (p : IsProj e) (q : IsProj e') (ne : A ≠ 0) :
    ∃ i j, A i j ≠ 0 ∧ ∀ m m', Gap e ((H u).ep j) m → Gap e' ((H u).ep j) m' → m + m' ≤ n := by
  obtain ⟨⟨i, x⟩, ne, max⟩ := Set.exists_max_image {k : _ × _ | A k.1 k.2 ≠ 0} (fun k => ((H u).ep k.2).length) (Set.toFinite _)
    (by simpa [← Matrix.ext_iff, Set.Nonempty] using ne)
  refine ⟨i, x, ne, fun m m' g g' => ?_⟩
  have ep := h.deg.ep ne
  obtain ⟨d, hom, _⟩ := h.deg
  let S := stalks u
  have sum (v) : (A *ᵥ v) i = ∑ j : Sub u with walk u j.1 = walk u x.1, integral u (S.c j * v) * (A *ᵥ S.P j) i := by
    simp only [mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]; congr! 1 with k
    by_cases z : A i k = 0
    · simp [z]
    rw [S.expand v k, show walk u k.1 = walk u x.1 by simpa [wordOf_endpoint] using (h.deg.ep z).symm.trans ep, Finset.mul_sum]; congr! 1; ring
  have : (A *ᵥ e *ᵥ Pi.single x 1) i ≠ 0 := by rw [mulVec_mulVec, h.right]; simpa using ne
  rw [sum] at this
  obtain ⟨j, mem, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  have := g'.lead q.deg (hom.maps (S.P_mem j)) (by rw [mulVec_mulVec, h.left])
    (fun k ne => let ⟨l, a, _⟩ := exists_ne_of_mulVec ne; h.deg.ep a ▸ max (k, l) a) ep (right_ne_zero_of_mul ne)
  by_contra lt
  have z := g.eq_zero p (compactConj_mem_word (S.c_mem j)) (fun k ne => by simp only [wordOf_endpoint]; exact (S.supp j k (by simpa using ne)).trans (by simpa using mem)) (by omega)
  have f : Satake.flip e = e.map cj := by rw [← flip_flip (e.map cj), ← adj_eq, p.adj]
  have : Satake.flip e *ᵥ S.c j = 0 := funext fun k => by simpa [f, mulVec, dotProduct] using congr(cj ($z k))
  rw [← integral_flip p.hom.keeps, this] at ne; simp at ne

end ArthurParameters.Soergel
