import Gln.GaussianModel.ArthurParameters.Satake.Cellular

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open MvPolynomial (X aeval)
variable {ι I J K : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [Fintype J] {r c : Frac ι} {i d : ℤ} {u u' w : List C.Node}

def spP : Pol ι →ₐ[ℂ] Pol ι := aeval fun o => o.elim 0 fun i => X (some i)

@[simp] theorem spP_none : spP (X none : Pol ι) = 0 := by simp [spP]

@[simp] theorem spP_wtP (μ : ι → ℤ) : spP (wtP μ) = wtP μ := by simp [spP, wtP]

abbrev Sp (r c : Frac ι) : Prop := HasValue (frac.comp spP) r c

theorem specialization_δ : Sp (δ : Frac ι) 0 := by simpa [δ] using hasValue_frac (frac.comp spP) (X none : Pol ι)

theorem specialization_wt (μ : ι → ℤ) : Sp (wt μ) (wt μ) := by simpa [frac_wtP] using hasValue_frac (frac.comp spP) (wtP μ)

@[simp] theorem root_zero (α : C.Root) : root (⟨α, 0⟩ : C.AffRoot) = wt α.wt := by simp [root]

theorem specializesTo_root (a : C.AffRoot) : Sp (root a) (root (⟨a.root, 0⟩ : C.AffRoot)) := by
  simpa [root, Int.cast_smul_eq_zsmul] using (specialization_wt a.root.wt).add (specialization_δ.smul a.level)

@[simp] theorem fin_shift (w : C.Weyl) : (fin w).shift = 0 := rfl

@[simp] theorem fin_lin (w : C.Weyl) : (fin w).lin = w := rfl

theorem HasValue.act (h : Sp r c) (w : C.AffWeyl) : Sp (w • r) (fin w.lin • c) := by
  have e (p) : frac (spP (affineWeylPolynomialAction₂ w p)) = fin w.lin • frac (spP p) := by
    rw [smul_frac, ← spP.comp_apply, pol_ext (f := spP.comp (affineWeylPolynomialAction₂ w)) (g := (affineWeylPolynomialAction₂ (fin w.lin)).comp spP) (by simp) (by simp [affineWeylPolynomialAction_wtP]) p, AlgHom.comp_apply]
  obtain ⟨n, d, ne, p, q⟩ := h
  simp only [AlgHom.comp_apply] at ne q
  exact ⟨affineWeylPolynomialAction₂ w n, affineWeylPolynomialAction₂ w d, by simpa only [AlgHom.comp_apply, e, smul_ne_zero_iff_ne], by simp [← smul_frac, ← p], by simp [e, ← q]⟩

theorem specializesTo_form (h : r ∈ forms ι d) : ∃ c ∈ forms ι d, Sp r c ∧ δ⁻¹ * (r - c) ∈ forms ι (d - 1) := by
  suffices ∃ t ∈ forms ι (d - 1), Sp r (r - δ * t) from
    let ⟨t, m, p⟩ := this; ⟨_, sub_mem h (mul_mem_forms δ_mem m), p, by simpa [δ_ne_zero]⟩
  refine forms_induction (P := fun d r => ∃ t ∈ forms ι (d - 1), Sp r (r - δ * t)) h (fun _ => ⟨0, by simp [HasValue.zero]⟩) ⟨0, by simp [HasValue.one]⟩
    (fun _ _ _ ⟨_, m, p⟩ ⟨_, k, q⟩ => ⟨_, add_mem m k, by convert p.add q using 1; ring⟩)
    (fun _ _ z ⟨_, m, p⟩ => ⟨_, Submodule.smul_mem _ z m, by simpa [smul_sub] using p.smul z⟩) ?_
  rintro d r _ m k (rfl | ⟨μ, rfl⟩) ⟨t, l, p⟩
  exacts [⟨r, by simpa, by simpa using specialization_δ.mul p⟩, ⟨_, mul_mem_forms k l, by convert (specialization_wt μ).mul p using 1; ring⟩]

theorem HasValue.self (h : Sp r c) : Sp c c := by
  have e (p : Pol ι) : spP (spP p) = spP p := pol_ext (f := spP.comp spP) (by simp) (by simp) p
  obtain ⟨n, d, ne, -, q⟩ := h
  exact ⟨spP n, spP d, by simpa [e] using ne, q, by simpa [e] using q⟩

def Near (r s : Frac ι) : Prop := ∃ c, Sp r c ∧ Sp s c

namespace Near
variable {r' s s' : Frac ι}

theorem near_of_specializesTo (h : Sp r c) : Near r c := ⟨c, h, h.self⟩

theorem of_form (h : r ∈ forms ι d) : Near r r := let ⟨c, _, p, _⟩ := specializesTo_form h; ⟨c, p, p⟩

theorem zero : Near (0 : Frac ι) 0 := near_of_specializesTo .zero

theorem one : Near (1 : Frac ι) 1 := near_of_specializesTo .one

theorem symm : Near r s → Near s r := fun ⟨c, p, q⟩ => ⟨c, q, p⟩

theorem sp : Near r s → Sp s c → Sp r c := fun ⟨_, p, q⟩ h => q.unique h ▸ p

theorem trans (h : Near r s) : Near s c → Near r c := fun ⟨_, p, q⟩ => ⟨_, h.sp p, q⟩

theorem add : Near r r' → Near s s' → Near (r + s) (r' + s') := fun ⟨_, p, q⟩ ⟨_, p', q'⟩ => ⟨_, p.add p', q.add q'⟩

theorem sub : Near r r' → Near s s' → Near (r - s) (r' - s') := fun ⟨_, p, q⟩ ⟨_, p', q'⟩ => ⟨_, p.sub p', q.sub q'⟩

theorem mul : Near r r' → Near s s' → Near (r * s) (r' * s') := fun ⟨_, p, q⟩ ⟨_, p', q'⟩ => ⟨_, p.mul p', q.mul q'⟩

theorem pow (n : ℕ) : Near r r' → Near (r ^ n) (r' ^ n) := fun ⟨_, p, q⟩ => ⟨_, p.pow n, q.pow n⟩

theorem smul (z : ℂ) : Near r r' → Near (z • r) (z • r') := fun ⟨_, p, q⟩ => ⟨_, p.smul z, q.smul z⟩

theorem act {x y : C.AffWeyl} (e : x.lin = y.lin) : Near r r' → Near (x • r) (y • r') := fun ⟨_, p, q⟩ => ⟨_, p.act x, e ▸ q.act y⟩

theorem root {a b : C.AffRoot} (e : a.root = b.root) : Near (root a) (root b) := ⟨_, specializesTo_root a, e ▸ specializesTo_root b⟩

theorem div {a b : C.AffRoot} (e : a.root = b.root) : Near r r' → Near (r / Satake.root a) (r' / Satake.root b) := fun ⟨_, p, q⟩ =>
  ⟨_, p.div (specializesTo_root a) (root_ne_zero _), e ▸ q.div (specializesTo_root b) (root_ne_zero _)⟩

theorem sum {S : Finset K} {r s : K → Frac ι} (h : ∀ i, Near (r i) (s i)) : Near (∑ i ∈ S, r i) (∑ i ∈ S, s i) := by
  choose c p q using h; exact ⟨_, .sum S fun i _ => p i, .sum S fun i _ => q i⟩

theorem of_walled (h : r ∈ walled C) : Near r r := by
  obtain ⟨l, h⟩ := h
  induction l generalizing r with
  | nil => obtain ⟨p, rfl⟩ := exists_frac (r := r) (by simpa using h); exact ⟨_, hasValue_frac .., hasValue_frac ..⟩
  | cons a l ih => simpa using (ih (r := Satake.root a * r) (by simpa [mul_assoc, mul_left_comm] using h)).div (a := a) rfl

theorem ite (p : Prop) [Decidable p] (h : Near r r') : Near (if p then r else 0) (if p then r' else 0) := by split_ifs; exacts [h, zero]

end Near

def Close (A B : Matrix K I (Frac ι)) : Prop := ∀ y x, Near (A y x) (B y x)

theorem Close.symm {A B : Matrix K I (Frac ι)} (h : Close A B) : Close B A := fun y x => (h y x).symm

theorem Close.trans {A B E : Matrix K I (Frac ι)} (p : Close A B) (q : Close B E) : Close A E := fun y x => (p y x).trans (q y x)

theorem Close.one [DecidableEq I] : Close (1 : Matrix I I (Frac ι)) 1 := fun _ _ => .ite _ .one

theorem Close.mul {A A' : Matrix K J (Frac ι)} {B B' : Matrix J I _} (p : Close A A') (q : Close B B') : Close (A * B) (A' * B') :=
  fun _ _ => .sum fun _ => (p ..).mul (q ..)

theorem Close.mulVec {A A' : Matrix K J (Frac ι)} {v v'} (p : Close A A') (q : ∀ x, Near (v x) (v' x)) (y) : Near ((A *ᵥ v) y) ((A' *ᵥ v') y) :=
  .sum fun _ => (p ..).mul (q ..)

def flat (s : C.Node) : C.AffRoot := ⟨s.aff.root, 0⟩

variable {a b : C.Node → C.AffRoot}

theorem step_lin {a b : C.AffRoot} (e : a.root = b.root) (c) : (step a c).lin = (step b c).lin := by cases c <;> simp [e]

theorem walk_flat (x : Sub w) : walkOf flat w x.1 = fin (walk w x.1).lin := by
  induction w, x using Sub.induction with
  | nil => simp
  | step s w b x ih => cases b <;> simp [ih]; ext1 <;> simp [flat]

theorem exists_near (e : ∀ s, (a s).root = (b s).root) {v} (m : v ∈ (wordOf a w).L d) : ∃ z ∈ (wordOf b w).L d, ∀ x, Near (v x) (z x) := by
  induction w generalizing d with
  | nil => exact ⟨v, m, fun x => .of_form (word_forms m x)⟩
  | cons s w ih =>
    obtain ⟨v, p, v', q, k⟩ := Obj.exists_up ((Same.word ..).mem.1 m)
    obtain ⟨⟨z, p, n⟩, z', q, n'⟩ := And.intro (ih p) (ih q)
    refine ⟨_, (Same.word ..).symm.mem.1 (add_mem (Obj.up_mem _ p) (Obj.left _ (root_mem (b s)) (Obj.up_mem _ q))), Sub.cons.surjective.forall.2 fun x => ?_⟩
    rw [congrFun k x]
    exact ((n _).act (step_lin (e s) _)).add ((Near.root (e s)).mul ((n' _).act (step_lin (e s) _)))

theorem div_δ_mem {v} (m : v ∈ (wordOf a w).L d) (h : ∀ x, Near (v x) 0) : (δ⁻¹ : Frac ι) • v ∈ (wordOf a w).L (d - 1) := by
  induction w generalizing d with
  | nil => exact Obj.mem_free.2 fun x => by obtain ⟨c, -, p, q⟩ := specializesTo_form (word_forms m x); simpa [p.unique ((h x).sp .zero)] using q
  | cons s w ih =>
    rw [mem_cons] at m ⊢
    exact ⟨ih m.1 fun _ => h _, Obj.congr (ih m.2 fun x => by simpa using ((h _).sub ((h _).act (x := (a s).refl) rfl)).div (a := a s) rfl) fun x => by simp; ring⟩

theorem flat_specializesTo {v z} (m : v ∈ (wordOf a w).L d) (h : ∀ x, Sp (v x) (z x)) (e : ∀ s, (a s).root = s.aff.root := by exact fun _ => rfl) : z ∈ (wordOf flat w).L d := by
  induction w generalizing d with
  | nil => exact Obj.mem_free.2 fun x => by obtain ⟨c, q, p, -⟩ := specializesTo_form (word_forms m x); simpa [p.unique (h x)] using q
  | cons s w ih =>
    rw [mem_cons] at m ⊢
    refine ⟨ih m.1 fun _ => h _, ih m.2 fun x => ?_⟩
    have := ((h (.cons (false, x))).sub ((h (.cons (true, x))).act (a s).refl)).div (specializesTo_root (a s)) (root_ne_zero _)
    rwa [show fin (a s).refl.lin = (flat s).refl by ext1 <;> simp [flat, e], e] at this

theorem flat_induction {N : Obj C J} (f : (Sub w → Frac ι) →+ J → Frac ι) (lin : ∀ v, f ((δ : Frac ι) • v) = (δ : Frac ι) • f v)
    (h : ∀ i, ∀ v ∈ (H w).L i, ∀ z, (∀ x, Sp (v x) (z x)) → f z ∈ N.L (i + d)) {v} (m : v ∈ (wordOf flat w).L i) : f v ∈ N.L (i + d) := by
  induction i using Int.strongRec (m := 0) generalizing v with
  | lt i lt => rw [show v = 0 from funext fun x => forms_neg (word_forms m x)]; simp
  | ge i _ ih =>
    obtain ⟨v', k, n⟩ := exists_near (b := Node.aff) (fun _ => by rfl) m
    choose z p q using n
    have := flat_specializesTo m p
    convert add_mem (h _ _ k z q) (N.left δ_mem (ih (i - 1) (by omega) (div_δ_mem (sub_mem m this) fun x => by simpa using (Near.near_of_specializesTo (p x)).sub (.near_of_specializesTo (p x).self))))
    simp [← lin, δ_ne_zero]

theorem exists_single (x : Sub w) : ∃ r c, Sp r c ∧ c ≠ 0 ∧ Pi.single x r ∈ (wordOf a w).L w.length := by
  induction w, x using Sub.induction with
  | nil => exact ⟨1, 1, .one, one_ne_zero, Obj.congr (const_mem_word one_mem_forms _) (by simp [Pi.single_apply, eq_iff_true_of_subsingleton]) rfl⟩
  | step s w b x ih =>
    obtain ⟨r, c, p, ne, m⟩ := ih
    refine ⟨_, _, (specializesTo_root (a s)).mul (p.act (step (a s) b)), mul_ne_zero (root_ne_zero _) ((smul_ne_zero_iff_ne _).2 ne), mem_cons.2 ⟨?_, Obj.congr m (fun y => ?_) (by simp)⟩⟩
    · cases b
      exacts [Obj.congr (Obj.left' _ (root_mem (a s)) m) (by simp [Pi.single_apply]) (by simp; ring), Obj.congr (zero_mem _) (by simp) rfl]
    · by_cases e : y = x <;> cases b <;> simp [e]

theorem IsHom.close {A} (h : IsHom (wordOf a u) (wordOf a u') d A) : Close A A := fun y x => by
  obtain ⟨r, c, p, ne, m⟩ := exists_single (a := a) x
  obtain ⟨z, -, q, -⟩ := specializesTo_form (word_forms (h.maps m) y)
  have : r ≠ 0 := fun e => ne (p.unique (by rw [e]; exact .zero))
  have : Sp (A y x) (z / c) := by simpa [this] using q.div p ne
  exact ⟨_, this, this⟩

theorem IsHom.exists_flat {A} (h : IsHom (H u) (H u') d A) : ∃ B, IsHom (wordOf flat u) (wordOf flat u') d B ∧ Keeps (H u) (H u') B ∧ Close A B := by
  choose B p _ using h.close
  have k : Keeps (H u) (H u') (of B) := fun y x ne => h.ep y x fun e => ne ((p y x).unique (by rw [e]; exact .zero))
  refine ⟨of B, ⟨fun y x ne => ?_, flat_induction (of B).mulVecLin.toAddMonoidHom (mulVec_smul _ _) fun i v m z q =>
    flat_specializesTo (h.maps m) fun y => .sum _ fun x _ => (p y x).mul (q x)⟩, k, fun y x => .near_of_specializesTo (p y x)⟩
  have := k y x ne
  simp only [wordOf_endpoint, walk_flat, walk] at this ⊢; rw [this]

theorem IsHom.div_δ {A B} (p : IsHom (wordOf a u) (wordOf a u') d A) (q : IsHom (wordOf a u) (wordOf a u') d B) (h : Close A B) :
    ∃ E, IsHom (wordOf a u) (wordOf a u') (d - 1) E ∧ A = B + (δ : Frac ι) • E :=
  ⟨(δ⁻¹ : Frac ι) • (A - B), ⟨fun y x ne => (p.sub q).ep y x (right_ne_zero_of_mul ne), fun m => by
    rw [smul_mulVec, ← add_sub_assoc]
    exact div_δ_mem ((p.sub q).maps m) fun y => by
      simpa [sub_mulVec] using (h.mulVec (fun x => .of_form (word_forms m x)) y).sub (q.close.mulVec (fun x => .of_form (word_forms m x)) y)⟩, by simp [δ_ne_zero]⟩

theorem IsHom.exists_lift {B} (h : IsHom (wordOf flat u) (wordOf flat u') d B) (k : Keeps (H u) (H u') B) : ∃ A, IsHom (H u) (H u') d A ∧ Close A B := by
  classical
  induction u generalizing u' d with
  | nil =>
    obtain ⟨v, m, n⟩ := exists_near (b := Node.aff) (fun _ => by rfl) (h.mem (j := d) (const_mem_word one_mem_forms []))
    have n (y x) : Near (v y) (B y x) := by simpa [mulVec, dotProduct, Unique.eq_default x] using (n y).symm
    obtain ⟨V, c, t⟩ := triangularCoordinates_word bruhat u'
    obtain ⟨U, tu, vu, uv⟩ := c.exists_inv (p := fun k i => bruhat.ReflectionOrder ((H u').ep i) ((H u').ep k)) (fun _ => .refl) (fun p q => q.trans p) t
    have one {x : C.AffWeyl} (p : bruhat.ReflectionOrder 1 x) : x = 1 := (p.lt.resolve_right (by simp [bruhat])).symm
    let z := ∑ j with (H u').ep j = 1, fun i => (H u').ep i • (V *ᵥ (H u').rv v) j * (H u').ep i • U i j
    have mz : z ∈ (H u').L d := sum_mem fun j _ => Obj.right _ (c.mem.1 m j) (c.basis vu j)
    have supp (i) (ne : (H u').ep i ≠ 1) : z i = 0 := by
      simp only [z, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j e => by simp [of_not_not fun n => ne (one ((Finset.mem_filter.1 e).2 ▸ tu i j n))]
    refine ⟨.of fun i _ => z i, ⟨fun i _ => not_imp_comm.1 (supp i),
      fun a => Obj.congr (Obj.left' _ (word_forms a default) mz) (by simp [mulVec, dotProduct, mul_comm])⟩, fun i x => ?_⟩
    refine .trans ?_ (n i x)
    rw [show v i = (H u').ep i • ∑ j, U i j * (V *ᵥ (H u').rv v) j from show _ = _ • (U *ᵥ _) i by simp [uv, Obj.rv], Finset.smul_sum]
    simp only [z, of_apply, Finset.sum_apply]; rw [Finset.sum_filter]
    refine .sum fun j => ?_
    rw [smul_mul', mul_comm]
    have p := Near.of_form (word_forms (c.basis vu j) i)
    split_ifs with e
    · exact p.mul (.act rfl (.of_form (c.mem.1 m j)))
    suffices Near (∑ _ : Sub u', 0) ((V *ᵥ (H u').rv v) j) by simpa using p.mul (this.act (x := (H u').ep i) rfl)
    refine .sum fun y => ?_
    by_cases z : V j y = 0
    · simpa [z] using .zero
    simpa [Obj.rv, of_not_not fun ne => e (one ((show (H u').ep y = 1 from k y x ne) ▸ t j y z))] using (Near.of_walled (c.walled j y)).mul ((n y x).symm.act (x := ((H u').ep y)⁻¹) rfl)
  | cons s u ih =>
    obtain ⟨A, p, n⟩ := ih (u' := s :: u') ((isHom_adjoint.2 (h.submatrix (.word ..) (.refl _))).submatrix (.refl _) (Same.word ..).symm) fun y x ne => by
      obtain ⟨y, rfl⟩ := Sub.cons.surjective y
      simp [k y.2 (.cons (y.1, x)) (right_ne_zero_of_smul (right_ne_zero_of_mul ne)), (Same.word ..).ep]
    refine ⟨_, (isHom_adjoint.1 ((p.submatrix (.refl _) (.word ..)).congr ((adjoint s.aff).apply_symm_apply _).symm rfl)).submatrix (Same.word ..).symm (.refl _),
      fun y => Sub.cons.surjective.forall.2 fun x => ?_⟩
    convert ((n (.cons (x.1, y)) x.2).div (a := s.aff) (b := flat s) rfl).act (step_lin (a := s.aff) (b := flat s) rfl x.1) using 1
    · rfl
    obtain ⟨_ | _, x⟩ := x <;> simp

end ArthurParameters.Satake
