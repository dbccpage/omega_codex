import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.OrdinaryCohomology
import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.StandardSummands

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open Matrix Cartan Satake ComplexOrder IsProj
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {n : ℕ} {u : List C.Node} {s : C.Node} {e : Mat u u} {w y : C.AffWeyl}

def parts (n : ℕ) (e : Mat u u) : AddSubmonoid (Mat u u) :=
  .closure {x | ∃ (y : C.AffWeyl) (B : Std y) (a : _), y.length < n ∧ Maps B.e e 0 a ∧ adj a * a = B.e ∧ x = a * adj a}

def squares (n : ℕ) (u : List C.Node) : AddSubmonoid (Mat u u) :=
  .closure {x | ∃ (y : C.AffWeyl) (B : Std y) (f : Mat u B.D), y.length < n ∧ Deg 1 f ∧ B.e * f = f ∧ x = adj f * f}

theorem Std.exists_isometry (B : Std y) (k : B.proj.graded.Hodge) (p : IsProj e) (h : p.graded.Hodge) (g : ∀ y, Gap e y 0) (n : ¬Gap e y 1) :
    ∃ a, Maps B.e e 0 a ∧ adj a * a = B.e := by
  obtain ⟨a, m, i, ne⟩ : ∃ a, Maps B.e e 0 a ∧ ∃ i, a i (Soergel.top _) ≠ 0 := by
    contrapose! n; intro d v m supp f lt
    by_contra ne
    have := mt (g y d v m supp f) ne
    obtain ⟨a, q, col⟩ := B.red.exists_column m supp
    refine ne (f ▸ funext fun i => ?_)
    have := n _ (Deg.maps (f := a) (by convert q; omega) B.proj p) i
    rw [B.red.mul_top B.red B.proj.deg] at this
    simpa [B.top, mul_apply, col, ← mul_div_assoc, ← Finset.sum_div, (cell_mem y).2, mulVec, dotProduct] using this
  obtain ⟨c, eq⟩ := B.scalar ((m.adj B.proj p).mul m)
  obtain ⟨d, hom, _⟩ := m.deg
  have ep := (m.deg.ep ne).trans B.red.ep_top_eq
  have one := one_mem_word B.D; have := B.red.length
  obtain ⟨z, mz, ne⟩ := (g y).exists_integral p (hom.maps one) (by rw [mulVec_mulVec, m.left])
    (fun i ne => let ⟨j, ne, _⟩ := exists_ne_of_mulVec ne; m.deg.ep ne ▸ B.red.length_le j) ep (by rwa [B.red.mulVec_one m.deg ep]) (by omega)
  have pos := h.pos (B.proj.bar_prim p m B.proj.one_prim) (by
    rw [m.deg.bar_ord (B.proj.hom.maps one), mulVec_mulVec, m.right]; exact ord_ne_zero (hom.maps one) mz ne)
  rw [B.proj.Q_bar p m.deg eq B.proj.one_prim.1] at pos
  obtain ⟨r, big, rfl⟩ := RCLike.pos_iff_exists_ofReal.1 (pos_of_mul_pos_left pos (k.semi _ _ B.proj.one_prim))
  refine ⟨_, m.smul (√r⁻¹ : ℝ), ?_⟩
  simp only [adj_smul, Matrix.smul_mul, Matrix.mul_smul, eq, smul_smul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_pos.2 big).le]
  rw [show (r⁻¹ : ℝ) * (RCLike.ofReal r : ℂ) = 1 by simp [big.ne'], one_smul]

theorem IsProj.split (p : IsProj e) (h : p.graded.Hodge) (g : ∀ y, Gap e y 0) (ih : ∀ y : C.AffWeyl, y.length < n → ∃ B : Std y, B.proj.graded.Hodge) :
    ∃ x, IsProj x ∧ (∀ y, y.length < n → Gap x y 1) ∧ e - x ∈ parts n e := by
  suffices ∀ (k : ℕ) f, IsProj f → e * f = f → f.trace = k → ∃ x, IsProj x ∧ (∀ y, y.length < n → Gap x y 1) ∧ f - x ∈ parts n e from
    let ⟨k, t, _⟩ := exists_rank p.idem; this k e p p.idem t
  intro k; induction k using Nat.strong_induction_on with | _ k less
  intro f q sub t
  by_cases! z : ∀ y, y.length < n → Gap f y 1
  · exact ⟨f, q, z, by simp⟩
  obtain ⟨y, lt, z⟩ := z
  obtain ⟨B, hodge⟩ := ih y lt
  obtain ⟨a, m, eq⟩ := B.exists_isometry hodge q (q.hodge_of_isometry p ⟨q.deg, sub, q.idem⟩ (by rw [q.adj, q.idem]) h) (fun y => (g y).of_mul sub) z
  have m' : Maps f f 0 (a * Soergel.adj a) := m.mul (m.adj B.proj q)
  have ea : e * a = a := by rw [← m.left, ← Matrix.mul_assoc, sub]
  have q' : IsProj (f - a * Soergel.adj a) := ⟨q.deg.sub m'.deg, by
    rw [mul_sub, sub_mul, sub_mul, q.idem, m'.left, m'.right, ← Matrix.mul_assoc, Matrix.mul_assoc a, eq, m.right]; simp, by simp [q.adj, adj_mul, m.deg.adj_adj]⟩
  obtain ⟨j, t', -⟩ := exists_rank q'.idem
  obtain ⟨i, tb, ne⟩ := exists_rank B.proj.idem
  obtain ⟨x, px, gx, mem⟩ := less j (by
    have : i ≠ 0 := fun z => by simpa [ne z] using B.top
    rw [trace_sub, trace_mul_comm, eq, t, tb, sub_eq_iff_eq_add] at t'; norm_cast at t'; omega) _ q' (by rw [mul_sub, sub, ← Matrix.mul_assoc, ea]) t'
  exact ⟨x, px, gx, by convert add_mem mem (AddSubmonoid.subset_closure ⟨y, B, a, lt, ⟨m.deg, ea, m.right⟩, eq, rfl⟩) using 1; abel⟩

theorem IsProj.hodge_nil (p : IsProj e) (h : u = []) : p.graded.Hodge := by
  subst h
  have one := one_mem_word ([] : List C.Node)
  have line (a : Sub ([] : List C.Node) → ℂ) : ∃ c : ℂ, a = c • ord 1 := by
    induction a using ord_induction with
    | add _ _ p q => obtain ⟨⟨_, rfl⟩, _, rfl⟩ := And.intro p q; exact ⟨_, (add_smul ..).symm⟩
    | mem _ v m => exact ⟨_, (congrArg ord (funext fun x => by simp [Unique.eq_default x])).trans (ord_smul (word_forms m default) one)⟩
  have zero {k : ℕ} {a} (m : a ∈ part e k) : k = 0 ∨ a = 0 := by
    have : depth a = 0 := by obtain ⟨c, rfl⟩ := line a; simp [depth_ord one]
    simpa [this] using (mem_part.1 m).2.symm
  refine ⟨fun k a m => by obtain rfl | rfl := zero m <;> simp, fun k a m => ?_⟩
  obtain rfl | rfl := zero m.1
  · obtain ⟨c, rfl⟩ := line a; simpa [Graded.Q, graded_B, form_ord one one] using mul_star_self_nonneg c
  · simp [Graded.Q]

namespace Std
variable (B : Std w)

def Square : Prop := (Λ B.D - lam w • 1) * B.e ∈ squares w.length B.D

theorem semi_down (h : B.proj.graded.Hard) (l : ¬birkhoff.Low s w) : (B.proj.wh s).graded.Semi := fun k v m => by
  have p := B.proj; have q := p.wh s
  have zero {b} (f : Maps (wh s B.e) B.e (-1) b) : bar b v = 0 :=
    h (k + 1) _ (q.bar_mem p f.deg (by rw [f.left]) m.1) (by rw [q.pow_bar p f.deg, ((Graded.mem_prim _).1 m).2, map_zero])
  obtain ⟨a, b, a', b', ha, hb, ha', hb', -, -, e⟩ := B.descent l
  have := (mem_part.1 m.1).1
  rw [e, map_add, LinearMap.add_apply, ← ha.deg.bar_mul hb.deg, ← ha'.deg.bar_mul hb'.deg, zero hb, map_zero, zero_add] at this
  have z := ha'.deg.form_bar (bar b' v) ((q.graded.L ^ k) v)
  rw [this, ← q.pow_bar p ha'.deg.adj, zero (ha'.adj p q)] at z
  simp [Graded.Q, graded_B, z]

theorem hodge_up (h : B.proj.graded.Hodge) (sq : B.Square) (l : birkhoff.Low s w)
    (ih : ∀ y : C.AffWeyl, y.length < w.length → ∀ B : Std y, B.proj.graded.Hodge ∧ (B.proj.wh s).graded.Semi) : (B.proj.wh s).graded.Hodge := by
  let F := B.proj.fibration s
  refine F.hodge h fun ζ le k v m z => ?_
  obtain _ | k := k
  · exact z
  have pos {N} (mem : N ∈ squares w.length B.D) : 0 ≤ form v (bar (wh s N) (((F.tilt ζ).L ^ k) v)) := by
    induction mem using AddSubmonoid.closure_induction with
    | zero => simp
    | add _ _ _ _ p q => simpa using add_nonneg p q
    | mem _ mem =>
    obtain ⟨y, B', f, lt, p, e, rfl⟩ := mem
    have q := p.wh s
    have comm (k : ℕ) : (((B'.proj.fibration s).tilt ζ).L ^ k) (bar (wh s f) v) = bar (wh s f) (((F.tilt ζ).L ^ k) v) := by
      simp only [Fibration.tilt_pow, F, fibration_p, fibration_i, map_add, map_smul]
      rw [(B.proj.wh s).pow_bar _ q, deg_dot.bar_mul q, dot_whisker, ← p.bar_mul deg_dot, B.proj.pow_bar _ p, deg_rootDotMorphism.bar_mul p, q.bar_mul deg_rootDotMorphism, wh_mul_rootDotMorphism]
    have := (B'.proj.fibration s).semi_tilt (ih y lt B').1 (ih y lt B').2 le k (bar (wh s f) v) <| (Graded.mem_prim _).2
      ⟨(B.proj.wh s).bar_mem (B'.proj.wh s) q (by rw [← whisker_mul₂, e]) m, by rw [comm, z, map_zero]⟩
    rwa [Graded.Q, comm, Fibration.tilt_B, graded_B, q.form_bar, q.adj.bar_mul q, adj_whisker, ← whisker_mul₂] at this
  have comm (k : ℕ) : F.p (((F.tilt ζ).L ^ k) v) = (B.proj.graded.L ^ k) (F.p v) := (F.tilted ζ).p_pow k v
  have prim : F.p v ∈ B.proj.graded.prim k := (Graded.mem_prim _).2 ⟨Graded.cast (F.p_mem m), by rw [← comm, z, map_zero]⟩
  refine (F.tilted ζ).eq_zero h.hard ((Graded.mem_prim _).2 ⟨m, by rw [← Graded.L_pow, z, map_zero]⟩) (by_contra fun ne => ?_)
  obtain ⟨c, big, e⟩ := lam_ample l
  have fix := (mem_part.1 (Graded.pow_mem m k rfl)).1
  have := add_pos_of_nonneg_of_pos (pos sq) (mul_pos (Complex.zero_lt_real.2 (add_pos_of_pos_of_nonneg big le)) (h.pos prim ne))
  rw [whisker_mul₂, ← (((deg_Λ _).sub (Deg.one.left (lam_mem w))).wh s).bar_mul (B.proj.wh s).deg, fix, Graded.Q, ← comm, ← F.right] at this
  rw [← Graded.L_pow] at z
  generalize ((F.tilt ζ).L ^ k) v = v' at z this
  rw [F.tilt_L, graded_L, sub_eq_iff_eq_add.1 (Λ_cons e)] at z
  have z := congr(form v $z)
  simp only [map_add, LinearMap.add_apply, Deg.one.bar_left (lam_mem _), map_smul, LinearMap.smul_apply, ← deg_rootDotMorphism.bar_mul deg_dot, map_zero, F, fibration_p,
    fibration_i, graded_B, smul_eq_mul, Complex.ofReal_add] at z this
  exact this.ne' (by linear_combination z)

theorem whisker_mem_parts (l : birkhoff.Low s w) (h : (B.proj.wh s).graded.Hodge) (ih : ∀ y : C.AffWeyl, y.length < n → ∃ B : Std y, B.proj.graded.Hodge)
    (lt : w.length + 1 < n) : wh s B.e ∈ parts n (wh s B.e) := by
  obtain ⟨x, p, g, m⟩ := (B.proj.wh s).split h (B.gap_whisker l) ih
  obtain rfl : x = 0 := by_contra fun ne => by
    obtain ⟨-, j, -, k⟩ := p.maps.exists_bound p p ne
    have g := g _ (((B.red.cons l).length_le j).trans_lt ((cell_up l).2 ▸ lt))
    simpa using k _ _ g g
  simpa using m

theorem exists_next (l : birkhoff.Low s w) (h : (B.proj.wh s).graded.Hodge)
    (ih : ∀ y : C.AffWeyl, y.length < (s.refl * w).length → ∃ B : Std y, B.proj.graded.Hodge) : Nonempty (Std (s.refl * w)) ∧ ∀ B' : Std (s.refl * w),
    ∃ a, Maps B'.e (wh s B.e) 0 a ∧ adj a * a = B'.e ∧ wh s B.e - a * adj a ∈ parts (s.refl * w).length (wh s B.e) := by
  obtain ⟨x, p, g, m⟩ := (B.proj.wh s).split h (B.gap_whisker l) ih
  have r := B.red.cons l
  have {f} (m : f ∈ parts (s.refl * w).length (wh s B.e)) : f (Soergel.top _) (Soergel.top _) = 0 ∧ wh s B.e * f = f := by
    induction m using AddSubmonoid.closure_induction with
    | zero => simp
    | add _ _ _ _ p q => simp [mul_add, p, q]
    | mem _ m =>
      obtain ⟨y, B', a, lt, m, -, rfl⟩ := m
      exact ⟨Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (by_contra fun ne => lt.not_ge (r.ep_top_eq ▸ m.deg.ep ne ▸ B'.red.length_le i)) _, by
        rw [← Matrix.mul_assoc, m.left]⟩
  obtain ⟨t, sub⟩ := this m
  let X : Std (s.refl * w) := ⟨_, x, r, p, (sub_eq_zero.1 t).symm.trans (by simp [top_cons, B.top]), g⟩
  refine ⟨⟨X⟩, fun B' => ?_⟩
  obtain ⟨a, k, e, f⟩ := B'.exists_iso X
  rw [mul_sub, (B.proj.wh s).idem, sub_right_inj] at sub
  exact ⟨a, ⟨k.deg, by rw [← k.left, ← Matrix.mul_assoc, sub], k.right⟩, e, f ▸ m⟩

theorem square_up (sq : B.Square) (l : birkhoff.Low s w) (B' : Std (s.refl * w)) {a} (m : Maps B'.e (wh s B.e) 0 a) (iso : adj a * a = B'.e)
    (ih : ∀ y : C.AffWeyl, y.length < w.length → birkhoff.Low s y → ∀ B : Std y, wh s B.e ∈ parts (s.refl * w).length (wh s B.e)) : B'.Square := by
  obtain ⟨c, pos, e⟩ := lam_ample l
  have up := (cell_up l).2
  have : (Λ B'.D - lam (s.refl * w) • 1) * B'.e = adj a * (Λ (s :: B.D) - lam (s.refl * w) • 1) * a := by
    rw [← iso, ← Matrix.mul_assoc]; simp [Matrix.sub_mul, Matrix.mul_sub, m.deg.adj.comm]
  rw [Square, this, Λ_cons e, Matrix.mul_add, Matrix.add_mul]
  refine add_mem ?_ (AddSubmonoid.subset_closure ⟨w, B, _, by omega, (deg_dot.mul m.deg).smul (√c : ℝ), ?_, ?_⟩)
  rotate_left
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← dot_whisker, Matrix.mul_assoc, m.left]
  · simp only [adj_smul, adj_mul, adj_dot, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt pos.le, Matrix.mul_assoc]
  suffices ∀ N ∈ squares w.length B.D, adj a * wh s N * a ∈ squares (s.refl * w).length B'.D by simpa only [whisker_mul₂, Matrix.mul_assoc, m.left] using this _ sq
  refine fun N mem => AddSubmonoid.closure_induction ?_ (by simp) (fun _ _ _ _ p q => by simpa [Matrix.mul_add, Matrix.add_mul] using add_mem p q) mem
  rintro _ ⟨y, X, f, lt, p, e, rfl⟩
  have k : Maps B'.e (wh s X.e) 1 (wh s f * a) := ⟨(p.wh s).mul m.deg, by rw [← Matrix.mul_assoc, ← whisker_mul₂, e], by rw [Matrix.mul_assoc, m.right]⟩
  rw [show adj a * wh s (adj f * f) * a = adj (wh s f * a) * (wh s X.e * (wh s f * a)) by simp only [k.left, adj_mul, adj_whisker, whisker_mul₂, Matrix.mul_assoc]]
  generalize wh s f * a = F at k
  by_cases l : birkhoff.Low s y
  · refine AddSubmonoid.closure_induction (motive := fun (x : Mat _ (s :: X.D)) _ => adj F * (x * F) ∈ _) ?_ (by simp)
      (fun _ _ _ _ p q => by simpa [Matrix.mul_add, Matrix.add_mul] using add_mem p q) (ih y lt l X)
    rintro _ ⟨z, Z, g, lt, h, -, rfl⟩
    have k := (h.adj Z.proj (X.proj.wh s)).mul (k := 1) k
    exact AddSubmonoid.subset_closure ⟨z, Z, _, lt, k.deg, k.left, by simp [adj_mul, h.deg.adj_adj, Matrix.mul_assoc]⟩
  obtain ⟨g, b, g', b', -, hb, hg, -, -, -, e⟩ := X.descent l
  have zero {b} (h : Maps (wh s X.e) X.e (-1) b) : b * F = 0 := B'.eq_zero X (h.mul k rfl) (.inr ⟨rfl, by rintro rfl; omega⟩)
  have : adj F * g' = 0 := by simpa [adj_mul, hg.deg.adj_adj] using congr(adj $(zero (hg.adj X.proj (X.proj.wh s))))
  simp [e, Matrix.add_mul, Matrix.mul_assoc, zero hb, ← Matrix.mul_assoc (adj F), this]

end Std

theorem soergel (w : C.AffWeyl) :
    Nonempty (Std w) ∧ ∀ B : Std w, (B.proj.graded.Hodge ∧ B.Square) ∧ ∀ s, birkhoff.Low s w → (B.proj.wh s).graded.Hodge := by
  induction e : w.length using Nat.strong_induction_on generalizing w with | _ n ih
  subst e
  have ih (y : C.AffWeyl) (lt) := ih _ lt y rfl
  suffices Nonempty (Std w) ∧ ∀ B : Std w, B.proj.graded.Hodge ∧ B.Square from this.imp_right fun h B => ⟨h B, fun s l => B.hodge_up (h B).1 (h B).2 l fun y lt B =>
    let ⟨⟨h, _⟩, k⟩ := (ih y lt).2 B; ⟨h, (em _).elim (fun l => (k s l).semi) (B.semi_down h.hard)⟩⟩
  obtain rfl | ne := eq_or_ne w 1
  · refine ⟨⟨[], 1, .nil, ⟨.one, by simp, by simp⟩, by simp, by simp⟩, fun ⟨D, e, r, p, _, _⟩ => ?_⟩
    obtain rfl : D = [] := by simpa using r.length
    exact ⟨p.hodge_nil rfl, by simp [Std.Square, Λ_nil]⟩
  have ex (y lt) : ∃ B : Std y, B.proj.graded.Hodge := let ⟨⟨B⟩, h⟩ := ih y lt; ⟨B, (h B).1.1⟩
  obtain ⟨s, x, l, rfl⟩ := exists_low ne
  have up := (cell_up l).2
  obtain ⟨⟨B⟩, h⟩ := ih x (by omega)
  refine (B.exists_next l ((h B).2 s l) ex).imp_right fun k B' => ?_
  obtain ⟨a, m, e, -⟩ := k B'
  exact ⟨B'.proj.hodge_of_isometry _ m e ((h B).2 s l), B.square_up (h B).1.2 l B' m e fun y lt l X => X.whisker_mem_parts l (((ih y (by omega)).2 X).2 s l) ex (by omega)⟩

end ArthurParameters.Soergel
