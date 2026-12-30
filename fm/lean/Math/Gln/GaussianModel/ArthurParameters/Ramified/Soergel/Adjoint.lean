import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.Defs
import Gln.GaussianModel.ArthurParameters.Satake.Stalk

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open Matrix Cartan Satake
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {r : Frac ι} {d m n k : ℤ} {u u' u'' : List C.Node} {s : C.Node}

def cjP : Pol ι →+* Pol ι := MvPolynomial.eval₂Hom (MvPolynomial.C.comp (starRingEnd ℂ)) (-.X ·)

@[simp] theorem cjP_C (c) : cjP (.C c : Pol ι) = .C (starRingEnd ℂ c) := by simp [cjP]

@[simp] theorem cjP_X (o) : cjP (.X o : Pol ι) = -.X o := by simp [cjP]

theorem cjP_cjP (p : Pol ι) : cjP (cjP p) = p := by induction p using MvPolynomial.induction_on <;> simp [*]

def cj : Frac ι →+* Frac ι := IsFractionRing.lift (g := frac.toRingHom.comp cjP) (frac_injective.comp (Function.LeftInverse.injective cjP_cjP))

theorem weightConjugation_frac (p : Pol ι) : cj (frac p) = frac (cjP p) := IsFractionRing.lift_algebraMap ..

attribute [irreducible] cj

@[simp] theorem weightConjugation_involutive (r : Frac ι) : cj (cj r) = r := by obtain ⟨n, d, -, rfl⟩ := exists_div r; simp [weightConjugation_frac, cjP_cjP]

@[simp] theorem weightConjugation_const (c : ℂ) : cj (algebraMap ℂ (Frac ι) c) = algebraMap ℂ _ (starRingEnd ℂ c) := by
  simp only [← frac.commutes, weightConjugation_frac, MvPolynomial.algebraMap_eq, cjP_C]

@[simp] theorem compactConj_const_smul (c : ℂ) (r : Frac ι) : cj (c • r) = starRingEnd ℂ c • cj r := by simp [Algebra.smul_def]

@[simp] theorem compactConj_delta : cj (δ : Frac ι) = -δ := by simp [δ, weightConjugation_frac]

@[simp] theorem compactConj_wt (μ : ι → ℤ) : cj (wt μ) = -wt μ := by rw [← frac_wtP, weightConjugation_frac]; simp [wtP]

@[simp] theorem compactConj_root (a : C.AffRoot) : cj (root a) = -root a := by simp [root, add_comm]

@[simp] theorem weightConjugation_smul (w : C.AffWeyl) (r : Frac ι) : cj (w • r) = w • cj r := by
  have (p : Pol ι) : cj (w • frac p) = w • cj (frac p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add _ _ p q => simp [p, q]
    | mul_X p o ih =>
      obtain _ | i := o
      · simp [ih, show frac (.X none : Pol ι) = δ from rfl]
      · rw [← wtP_single, map_mul, frac_wtP]; simp [ih, smul_wt]; ring
  obtain ⟨n, d, -, rfl⟩ := exists_div r; simp [this]

theorem weightConjugation_mem (h : r ∈ forms ι d) : cj r ∈ forms ι d := by
  refine forms_induction (P := fun d r => cj r ∈ forms ι d) h (by simp) (by simpa using one_mem_forms) (fun _ _ _ p q => by simpa using add_mem p q)
    (fun _ _ c p => by simpa using Submodule.smul_mem _ (starRingEnd ℂ c) p) fun d r s _ m e p => ?_
  rw [map_mul]
  exact mul_mem_forms (i := 1) (by obtain rfl | ⟨μ, rfl⟩ := e <;> simpa using m) p

theorem origin_weightConjugation (h : r ∈ forms ι d) : origin (cj r) = starRingEnd ℂ (origin r) := by
  obtain rfl | ne := eq_or_ne d 0
  · obtain ⟨c, rfl⟩ := forms_zero h; simp
  · simp [origin_eq_zero h ne, origin_eq_zero (weightConjugation_mem h) ne]

theorem compactConj_mem_word {v} (h : v ∈ (H u).L d) : (fun x => cj (v x)) ∈ (H u).L d := by
  induction u generalizing d with
  | nil => exact Obj.mem_free.2 fun x => weightConjugation_mem (Obj.mem_free.1 h x)
  | cons s u ih => exact mem_cons.2 ⟨ih (mem_cons.1 h).1, Obj.congr (neg_mem (ih (mem_cons.1 h).2)) (by simp [div_neg])⟩

theorem compactConj_walls (x : Sub u) : cj (walls u x.1) = (-1) ^ u.length * walls u x.1 := by
  induction u, x using Sub.induction with
  | nil => simp [walls]
  | step s u b x ih => simp [walls, ih, smul_pow']; ring

theorem _root_.ArthurParameters.Satake.IsHom.map_weightConjugation {A : Mat u u'} (h : IsHom (H u) (H u') d A) : IsHom (H u) (H u') d (A.map cj) :=
  ⟨by simpa using h.ep, fun m => Obj.congr (compactConj_mem_word (h.maps (compactConj_mem_word m))) (by simp [mulVec, dotProduct])⟩

def adj : Mat u u' →+ Mat u' u := .mk' (fun A => Satake.flip (A.map cj)) fun _ _ => by ext; simp [Satake.flip]; ring

theorem adj_eq (A : Mat u u') : adj A = Satake.flip (A.map cj) := rfl

theorem adj_apply (A : Mat u u') (x y) : adj A x y = cj (A y x) * walls u x.1 / walls u' y.1 := rfl

theorem adj_mul (B : Mat u' u'') (A : Mat u u') : adj (B * A) = adj A * adj B := by simp only [adj_eq, Matrix.map_mul, flip_mul]

@[simp] theorem adj_one : adj (1 : Mat u u) = 1 := by simp [adj_eq]

theorem adj_smul (c : ℂ) (A : Mat u u') : adj (c • A) = starRingEnd ℂ c • adj A := by ext; simp [adj_apply, smul_div_assoc]

def Deg (n : ℤ) (A : Mat u u') : Prop := ∃ d, IsHom (H u) (H u') d A ∧ 2 * d + u.length = n + u'.length

theorem _root_.ArthurParameters.Satake.IsHom.toDeg {A : Mat u u'} (h : IsHom (H u) (H u') d A) (e : 2 * d + u.length = n + u'.length := by omega) : Deg n A := ⟨d, h, e⟩

namespace Deg
variable {A A' : Mat u u'} {B : Mat u' u''}

theorem hom (h : Deg n A) (e : 2 * d + u.length = n + u'.length := by omega) : IsHom (H u) (H u') d A := let ⟨_, h, _⟩ := h; h.cast

theorem one : Deg 0 (1 : Mat u u) := IsHom.one.toDeg

theorem mul (p : Deg m B) (q : Deg n A) (e : m + n = k := by omega) : Deg k (B * A) :=
  let ⟨_, p, _⟩ := p; let ⟨_, q, _⟩ := q; (p.mul q rfl).toDeg

theorem add (p : Deg n A) (q : Deg n A') : Deg n (A + A') := let ⟨_, p, _⟩ := p; (p.add q.hom).toDeg

theorem sub (p : Deg n A) (q : Deg n A') : Deg n (A - A') := let ⟨_, p, _⟩ := p; (p.sub q.hom).toDeg

theorem smul (c : ℂ) (p : Deg n A) : Deg n (c • A) := let ⟨_, p, _⟩ := p; (p.smul c).toDeg

theorem left (h : r ∈ forms ι 1) (p : Deg n A) (e : n + 2 = k := by omega) : Deg k (r • A) := let ⟨_, p, _⟩ := p; (p.left h rfl).toDeg

theorem adj_adj (p : Deg n A) : adj (adj A) = if n % 2 = 0 then A else -A := by
  obtain ⟨d, -, e⟩ := p
  have : adj (adj A) = (-1 : Frac ι) ^ (u.length - u'.length : ℤ) • A := by
    ext y x; have := walls_ne_zero u x.1; have := walls_ne_zero u' y.1
    simp [adj_apply, compactConj_walls, zpow_sub₀]; field_simp
  rw [this]; split_ifs
  · rw [Even.neg_one_zpow (Int.even_iff.2 (by omega)), one_smul]
  · rw [Odd.neg_one_zpow (Int.odd_iff.2 (by omega)), neg_one_smul]

protected theorem adj (p : Deg n A) : Deg n (adj A) := let ⟨_, p, _⟩ := p; p.map_weightConjugation.flip.toDeg

end Deg

structure IsProj (e : Mat u u) : Prop where
  deg : Deg 0 e
  idem : e * e = e
  adj : adj e = e

structure Maps (e : Mat u u) (e' : Mat u' u') (n : ℤ) (f : Mat u u') : Prop where
  deg : Deg n f
  left : e' * f = f
  right : f * e = f

section
variable {e : Mat u u} {e' : Mat u' u'} {e'' : Mat u'' u''} {f f' : Mat u u'} {g : Mat u' u''}

theorem IsProj.hom (p : IsProj e) : IsHom (H u) (H u) 0 e := p.deg.hom

theorem IsProj.maps (p : IsProj e) : Maps e e 0 e := ⟨p.deg, p.idem, p.idem⟩

theorem Deg.maps (h : Deg n f) (p : IsProj e) (q : IsProj e') : Maps e e' n (e' * f * e) :=
  ⟨(q.deg.mul h rfl).mul p.deg, by simp [← Matrix.mul_assoc, q.idem], by simp [Matrix.mul_assoc, p.idem]⟩

theorem Maps.mul (p : Maps e' e'' m g) (q : Maps e e' n f) (h : m + n = k := by omega) : Maps e e'' k (g * f) :=
  ⟨p.deg.mul q.deg, by rw [← Matrix.mul_assoc, p.left], by rw [Matrix.mul_assoc, q.right]⟩

theorem Maps.sub (p : Maps e e' n f) (q : Maps e e' n f') : Maps e e' n (f - f') :=
  ⟨p.deg.sub q.deg, by rw [Matrix.mul_sub, p.left, q.left], by rw [Matrix.sub_mul, p.right, q.right]⟩

theorem Maps.smul (c : ℂ) (p : Maps e e' n f) : Maps e e' n (c • f) := ⟨p.deg.smul c, by simp [p.left], by simp [p.right]⟩

protected theorem Maps.adj (h : Maps e e' n f) (p : IsProj e) (q : IsProj e') : Maps e' e n (adj f) :=
  ⟨h.deg.adj, by rw [← p.adj, ← adj_mul, h.right], by rw [← q.adj, ← adj_mul, h.left]⟩

end

theorem forall_cons {P : Sub (s :: u) → Prop} : (∀ x, P x) ↔ ∀ b x, P (.cons (b, x)) := Sub.cons.surjective.forall.trans Prod.forall

@[simp] theorem ep_cons_eq_step_mul (b) (x : Sub u) : (H (s :: u)).ep (.cons (b, x)) = step s.aff b * (H u).ep x := (Same.word ..).ep _

def wh (s : C.Node) : Mat u u' →+ Mat (s :: u) (s :: u') := .mk' (fun A => (whisker s.aff A).submatrix Sub.cons.symm Sub.cons.symm) fun _ _ => by rw [map_add]; rfl

@[simp] theorem whisker_apply₂ (A : Mat u u') (b c y x) : wh s A (.cons (b, y)) (.cons (c, x)) = if b = c then step s.aff c • A y x else 0 := rfl

theorem whisker_mul₂ (B : Mat u' u'') (A : Mat u u') : wh s (B * A) = wh s B * wh s A := by
  simp [← Matrix.ext_iff, forall_cons, mul_apply, Sub.sum_cons, Finset.smul_sum]

@[simp] theorem whisker_one : wh s (1 : Mat u u) = 1 := by simp [← Matrix.ext_iff, forall_cons, one_apply]

theorem adj_whisker (A : Mat u u') : adj (wh s A) = wh s (adj A) := by
  simp [← Matrix.ext_iff, forall_cons, adj_apply, walls, mul_left_comm _ (root _), mul_div_mul_left]

theorem _root_.ArthurParameters.Satake.IsHom.wh {A : Mat u u'} (h : IsHom (H u) (H u') d A) (s) : IsHom (H (s :: u)) (H (s :: u')) d (wh s A) :=
  (h.whisker _).submatrix (Same.word ..).symm (Same.word ..).symm

protected theorem Deg.wh {A : Mat u u'} (h : Deg n A) (s) : Deg n (wh s A) := let ⟨_, h, _⟩ := h; (h.wh s).toDeg (by simp; omega)

protected theorem IsProj.wh {e : Mat u u} (h : IsProj e) (s) : IsProj (wh s e) := ⟨h.deg.wh s, by rw [← whisker_mul₂, h.idem], by rw [adj_whisker, h.adj]⟩

protected theorem Maps.wh {e e'} {f : Mat u u'} (h : Maps e e' n f) (s) : Maps (wh s e) (wh s e') n (wh s f) :=
  ⟨h.deg.wh s, by rw [← whisker_mul₂, h.left], by rw [← whisker_mul₂, h.right]⟩

def dot (s : C.Node) (u) : Mat (s :: u) u := .of fun y x => if x = .cons (false, y) then 1 else 0

def rootDotMorphism (s : C.Node) (u) : Mat u (s :: u) := .of fun x y => if x = .cons (false, y) then root s.aff else 0

theorem dot_mulVec (v) : dot s u *ᵥ v = fun x => v (.cons (false, x)) := by ext; simp [mulVec, dotProduct, dot]

theorem deg_dot : Deg 1 (dot s u) :=
  ⟨0, ⟨by simp [dot], fun m => by simpa [dot_mulVec] using (mem_cons.1 m).1⟩, by simp [add_comm]⟩

theorem adj_dot : adj (dot s u) = rootDotMorphism s u := by
  ext x y; by_cases e : x = .cons (false, y) <;> simp [adj_apply, dot, rootDotMorphism, e, walls]

theorem deg_rootDotMorphism : Deg 1 (rootDotMorphism s u) := adj_dot (s := s) (u := u) ▸ deg_dot.adj

theorem adj_rootDotMorphism : adj (rootDotMorphism s u) = -dot s u := by rw [← adj_dot, deg_dot.adj_adj]; rfl

theorem dot_rootDotMorphism : dot s u * rootDotMorphism s u = root s.aff • 1 := by
  simp [← Matrix.ext_iff, mul_apply, dot, rootDotMorphism, one_apply, eq_comm]

theorem dot_whisker (A : Mat u u') : dot s u' * wh s A = A * dot s u := by simp [← Matrix.ext_iff, forall_cons, mul_apply, dot]

theorem wh_mul_rootDotMorphism (A : Mat u u') : wh s A * rootDotMorphism s u = rootDotMorphism s u' * A := by simp [← Matrix.ext_iff, forall_cons, mul_apply, rootDotMorphism, mul_comm]

theorem exists_fork (s : C.Node) (u) : ∃ f : Mat (s :: u) (s :: s :: u), Deg (-1) f ∧ dot s (s :: u) * f = 1 := by
  let g (y : Bool × Bool × Sub u) := (xor y.1 y.2.1, y.2.2)
  have h : IsHom ((H u).cons s.aff) (((H u).cons s.aff).cons s.aff) 0 (.of fun y x => if g y = x then 1 else 0) :=
    .of_up (by rintro ⟨_ | _, _ | _, y⟩ x ne <;> obtain rfl := (ite_ne_right_iff.1 ne).1 <;> simp [g]) fun m =>
      Obj.congr (Obj.up_mem _ (Obj.up_mem _ m)) (by rintro ⟨_ | _, _ | _, y⟩ <;> simp [mulVec, dotProduct, g])
  refine ⟨_, (h.submatrix (Same.word ..).symm (((Same.word ..).cons _).trans (Same.word ..)).symm).toDeg (by simp), ?_⟩
  simp [← Matrix.ext_iff, forall_cons, mul_apply, dot, g, one_apply, -mul_ite]

def lam (y : C.AffWeyl) : Frac ι := -∑ a ∈ y⁻¹.finite_inversions.toFinset, root a

theorem lam_mem (y : C.AffWeyl) : lam y ∈ forms ι 1 := neg_mem (sum_mem fun a _ => root_mem a)

@[simp] theorem lam_one : lam (1 : C.AffWeyl) = 0 := by simp [lam, AffWeyl.inversions]

theorem lam_mul (s : C.Node) (y) : lam (s.refl * y) = s.refl • lam y - root s.aff := by
  classical
  wlog p : birkhoff.Low s y
  · have := this s _ (birkhoff.low_mul.2 p); rw [refl_mul_refl] at this; simp [this, smul_sub]
  have : (s.refl * y)⁻¹.finite_inversions.toFinset = insert s.aff (y⁻¹.finite_inversions.toFinset.map (MulAction.toPerm s.refl).toEmbedding) := by
    ext; simp [AffWeyl.inversions_up p]
  rw [lam, this, Finset.sum_insert (by simp [AffWeyl.inversions])]; simp [lam, Finset.smul_sum, sub_eq_add_neg]

theorem lam_ample {y : C.AffWeyl} (p : birkhoff.Low s y) : ∃ c : ℝ, 0 < c ∧ lam (s.refl * y) = lam y - (c : ℂ) • root s.aff := by
  classical
  let S := y⁻¹.finite_inversions.toFinset
  let f (a : C.AffRoot) := a.root.wt ⬝ᵥ s.aff.root.co
  have le : ∑ a ∈ S, f a ≤ 0 := by
    have odd (a) : f (s.refl • a) = -f a := by simp [f, Root.refl_wt, -zsmul_eq_mul]; ring
    have : ∑ a ∈ S with s.refl • a ∈ S, f a = ∑ a ∈ S with s.refl • a ∈ S, -f a :=
      Finset.sum_equiv (MulAction.toPerm s.refl) (by simp [and_comm]) (by simp [odd])
    rw [Finset.sum_neg_distrib] at this
    rw [← Finset.sum_filter_add_sum_filter_not S (s.refl • · ∈ S)]
    refine add_nonpos (by omega) (Finset.sum_nonpos fun a m => ?_)
    obtain ⟨⟨q, n⟩, m⟩ : (a.Pos ∧ ¬(y⁻¹ • a).Pos) ∧ ((s.refl • a).Pos → (y⁻¹ • s.refl • a).Pos) := by simpa [S, AffWeyl.inversions] using m
    have m := m (s.smul_pos a q fun e => n (e ▸ p))
    have p : (y⁻¹ • s.aff).Pos := p
    rw [show y⁻¹ • s.refl • a = (y⁻¹ • s.aff).refl • y⁻¹ • a by simp [AffRoot.refl_smul, mul_smul]] at m
    rw [show f a = (y⁻¹ • a).root.wt ⬝ᵥ (y⁻¹ • s.aff).root.co by simp [f]]
    generalize y⁻¹ • a = a, y⁻¹ • s.aff = b at m n p
    obtain ⟨M, h⟩ := AffRoot.exists_height C
    simp only [h, AffRoot.refl_level, AffRoot.smul_root, AffRoot.refl_lin, Root.smul_wt, Root.refl_wt, sub_dotProduct, smul_dotProduct, smul_eq_mul] at m n p
    by_contra! lt; nlinarith [mul_pos lt p]
  refine ⟨(1 - ∑ a ∈ S, f a : ℤ), Int.cast_pos.2 (by omega), ?_⟩
  have (a : C.AffRoot) : s.refl • root a = root a - f a * root s.aff := by
    rw [root, smul_add, refl_wt]; simp [f]; ring
  rw [lam_mul, Complex.ofReal_intCast, Int.cast_smul_eq_zsmul, lam, smul_neg, Finset.smul_sum]
  simp only [this]; simp [S, ← Finset.sum_mul]; ring

def Λ (u : List C.Node) : Mat u u := diagonal fun x => lam ((H u).ep x)

theorem Λ_nil : Λ ([] : List C.Node) = 0 := by simp [Λ, wordOf_endpoint]

theorem Λ_cons {y : C.AffWeyl} {c : ℂ} (h : lam (s.refl * y) = lam y - c • root s.aff) :
    Λ (s :: u) - lam (s.refl * y) • 1 = wh s (Λ u - lam y • 1) + c • (rootDotMorphism s u * dot s u) := by
  refine Matrix.ext (forall_cons.2 fun b x => forall_cons.2 fun b' x' => ?_)
  by_cases e : x = x' <;> cases b <;> cases b' <;> simp [Λ, mul_apply, dot, rootDotMorphism, e]
  · rw [h]; ring
  · simp [lam_mul, smul_sub]

theorem deg_Λ : ∀ u : List C.Node, Deg 2 (Λ u)
  | [] => Λ_nil (C := C) ▸ ⟨1, .zero, rfl⟩
  | s :: u => by
    have := Λ_cons (s := s) (u := u) (y := 1) (c := 1) (by rw [lam_mul]; simp)
    rw [sub_eq_iff_eq_add.1 this]
    exact ((((deg_Λ u).sub (Deg.one.left (lam_mem _))).wh s).add ((deg_rootDotMorphism.mul deg_dot).smul _)).add (Deg.one.left (lam_mem _))

theorem adj_Λ : adj (Λ u) = -Λ u := by
  ext x y; by_cases e : x = y
  · simp [adj_apply, Λ, e, lam]
  · simp [adj_apply, Λ, e, Ne.symm e]

theorem Deg.comm {A : Mat u u'} (h : Deg n A) : Λ u' * A = A * Λ u := by
  obtain ⟨_, h, -⟩ := h
  ext y x; simpa [Λ, mul_comm] using h.keeps.swap lam y x

end ArthurParameters.Soergel
