import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.Adjoint
import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.LefschetzHodgeRiemann
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open Matrix Cartan Satake ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {r : Frac ι} {d j m n : ℤ} {u u' u'' : List C.Node} {s : C.Node} {v z : Sub u → Frac ι}
  {A : Mat u u'} {e : Mat u u} {e' : Mat u' u'} {a : Sub u → ℂ}

variable (u) in
structure Base where
  deg : Sub u → ℤ
  (Y Z : Mat u u)
  mem {d : ℤ} {v : Sub u → Frac ι} : v ∈ (H u).L d ↔ ∀ k, (Z *ᵥ v) k ∈ forms ι (d - deg k)
  inv : Z * Y = 1

theorem nonempty_base (u : List C.Node) : Nonempty (Base u) := by
  obtain ⟨V, c, -⟩ := triangularCoordinates_word bruhat u.reverse
  obtain ⟨U, -, vu, -⟩ := c.exists_inv (p := fun _ _ => True) (by simp) (by simp) (by simp)
  refine ⟨fun k => bruhat.codim u.reverse k.reverse.1, U.submatrix Sub.reverse Sub.reverse, V.submatrix Sub.reverse Sub.reverse, fun {d v} => ?_, by simp [vu]⟩
  have : (H u.reverse).rv (mirror v) = v ∘ Sub.reverse.symm := funext (Sub.reverse.surjective.forall.2 (by simp [Obj.rv, wordOf_endpoint]))
  rw [← mirror_mem, c.mem, Sub.reverse.surjective.forall, submatrix_mulVec_equiv, this]; rfl

def base (u : List C.Node) : Base u := (nonempty_base u).some

def gen (k : Sub u) : Sub u → Frac ι := (base u).Y *ᵥ Pi.single k 1

theorem coord_gen (k : Sub u) : (base u).Z *ᵥ gen k = Pi.single k 1 := by rw [gen, mulVec_mulVec, Base.inv, one_mulVec]

theorem gen_mem (k : Sub u) : gen k ∈ (H u).L ((base u).deg k) := (base u).mem.2 fun j => by
  by_cases e : j = k <;> simp [coord_gen, e, one_mem_forms]

theorem sum_gen (v : Sub u → Frac ι) : ∑ k, ((base u).Z *ᵥ v) k • gen k = v := by
  simp only [gen, ← mulVec_smul, ← mulVec_sum, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  rw [mulVec_mulVec, mul_eq_one_comm.1 (base u).inv, one_mulVec]

def ord : (Sub u → Frac ι) →ₗ[ℂ] Sub u → ℂ := origin.compLeft _ ∘ₗ (base u).Z.mulVecLin.restrictScalars ℂ

theorem ord_apply (k) : ord v k = origin (((base u).Z *ᵥ v) k) := rfl

theorem ord_gen (k : Sub u) : ord (gen k) = Pi.single k 1 := by ext j; by_cases e : j = k <;> simp [ord_apply, coord_gen, e]

@[elab_as_elim] theorem ord_induction {P : (Sub u → ℂ) → Prop} (add : ∀ a b, P a → P b → P (a + b)) (mem : ∀ d v, v ∈ (H u).L d → P (ord v)) (a) : P a := by
  induction a using Pi.single_induction with
  | zero => simpa using mem 0 0 (zero_mem _)
  | add _ _ p q => exact add _ _ p q
  | single k c => simpa [ord_gen, ← Pi.single_smul] using mem _ _ (Submodule.smul_mem _ c (gen_mem k))

theorem ord_smul (h : r ∈ forms ι j) (m : v ∈ (H u).L d) : ord (r • v) = origin r • ord v := by
  ext k; simp [ord_apply, mulVec_smul, origin_mul h ((base u).mem.1 m k)]

def bar : Mat u u' →ₗ[ℂ] (Sub u → ℂ) →ₗ[ℂ] Sub u' → ℂ where
  toFun A := Fintype.linearCombination ℂ fun k => ord (A *ᵥ gen k)
  map_add' _ _ := by ext; simp [add_mulVec]
  map_smul' _ _ := by ext; simp [smul_mulVec]

theorem Deg.bar_ord (h : Deg n A) (m : v ∈ (H u).L d) : bar A (ord v) = ord (A *ᵥ v) := by
  obtain ⟨_, h, -⟩ := h
  conv_rhs => rw [← sum_gen v]
  simp only [mulVec_sum, mulVec_smul, map_sum, ord_smul ((base u).mem.1 m _) (h.maps (gen_mem _))]; rfl

theorem Deg.bar_mul {B : Mat u' u''} (p : Deg m B) (q : Deg n A) (a) : bar B (bar A a) = bar (B * A) a := by
  obtain ⟨_, h, -⟩ := id q
  induction a using ord_induction with
  | add _ _ p q => simp [p, q]
  | mem d v m => rw [q.bar_ord m, p.bar_ord (h.maps m), (p.mul q rfl).bar_ord m, mulVec_mulVec]

theorem Deg.bar_left (p : Deg n A) (h : r ∈ forms ι 1) (a) : bar (r • A) a = 0 := by
  obtain ⟨_, q, -⟩ := id p
  induction a using ord_induction with
  | add _ _ p q => simp [p, q]
  | mem d v m => rw [(p.left h rfl).bar_ord m, smul_mulVec, ord_smul h (q.maps m), origin_eq_zero h one_ne_zero, zero_smul]

def depth : Module.End ℂ (Sub u → ℂ) := LinearMap.mulLeft ℂ fun k => ((u.length - 2 * (base u).deg k : ℤ) : ℂ)

theorem depth_ord (m : v ∈ (H u).L d) : depth (ord v) = (u.length - 2 * d : ℂ) • ord v := by
  ext k
  by_cases e : (base u).deg k = d
  · simp [depth, e]
  · simp [depth, ord_apply, origin_eq_zero ((base u).mem.1 m k) (by omega)]

theorem depth_eq (h : depth a = (n : ℂ) • a) {k} (ne : a k ≠ 0) : u.length - 2 * (base u).deg k = n :=
  Int.cast_injective (mul_right_cancel₀ ne (congrFun h k))

theorem Deg.depth_bar (p : Deg n A) (a) : depth (bar A a) = bar A (depth a - (n : ℂ) • a) := by
  obtain ⟨j, h, e⟩ := id p
  induction a using ord_induction with
  | add _ _ p q => simp [p, q]; abel
  | mem d v m =>
    simp only [depth_ord m, map_sub, map_smul, p.bar_ord m, depth_ord (h.maps m)]
    obtain rfl : n = 2 * j + u.length - u'.length := by omega
    push_cast; module

def form : (Sub u → ℂ) →ₗ⋆[ℂ] (Sub u → ℂ) →ₗ[ℂ] ℂ :=
  toLinearMapₛₗ₂' ℂ _ _ (.of fun j k => origin (integral u ((fun x => cj (gen j x)) * gen k)))

theorem pairing_mem (p : v ∈ (H u).L d) (q : z ∈ (H u).L j) : integral u ((fun x => cj (v x)) * z) ∈ forms ι (d + j - u.length) :=
  integral_mem (mul_mem_word (compactConj_mem_word p) q)

theorem form_ord (p : v ∈ (H u).L d) (q : z ∈ (H u).L j) : form (ord v) (ord z) = origin (integral u ((fun x => cj (v x)) * z)) := by
  have : (fun x => cj (v x)) * z = ∑ j, ∑ k, cj (((base u).Z *ᵥ v) j) • ((base u).Z *ᵥ z) k • ((fun x => cj (gen j x)) * gen k) := by
    conv_lhs => rw [← sum_gen v, ← sum_gen z]
    ext x; simp only [Pi.mul_apply, Finset.sum_apply, map_sum, Finset.sum_mul_sum]; congr! 2; simp; ring
  have p := (base u).mem.1 p; have q := (base u).mem.1 q
  rw [this, form, toLinearMapₛₗ₂'_apply]; simp only [map_sum, map_smul, smul_eq_mul]; congr! 2 with j _ k
  have m := pairing_mem (gen_mem j) (gen_mem k)
  rw [origin_mul (weightConjugation_mem (p j)) (mul_mem_forms (q k) m rfl), origin_mul (q k) m, origin_weightConjugation (p j)]; rfl

attribute [irreducible] bar form

theorem Deg.form_bar (p : Deg n A) (a b) : form (bar A a) b = form a (bar (adj A) b) := by
  obtain ⟨⟨_, h, -⟩, _, k, -⟩ := And.intro p p.adj
  induction a using ord_induction with
  | add _ _ p q => simp [p, q]
  | mem _ v m =>
  induction b using ord_induction with
  | add _ _ p q => simp [p, q]
  | mem _ z m' =>
    rw [p.bar_ord m, p.adj.bar_ord m', form_ord (h.maps m) m', form_ord m (k.maps m'), mul_comm _ (_ *ᵥ z), adj_eq, integral_flip h.map_weightConjugation.keeps, mul_comm]
    congr 3; ext; simp [mulVec, dotProduct]

theorem form_symm (a b : Sub u → ℂ) : starRingEnd ℂ (form a b) = (-1) ^ u.length * form b a := by
  induction a using ord_induction with
  | add _ _ p q => simp [p, q, mul_add]
  | mem _ v m =>
  induction b using ord_induction with
  | add _ _ p q => simp [p, q, mul_add]
  | mem _ z m' =>
    rw [form_ord m m', form_ord m' m, ← origin_weightConjugation (pairing_mem m m'), ← smul_eq_mul (_ ^ _), ← map_smul]
    simp only [integral_apply, map_sum cj, Finset.smul_sum]; congr! 2 with x
    obtain e | e := u.length.even_or_odd <;> simp [euler, compactConj_walls, e.neg_one_pow] <;> ring

theorem exists_dual (k : Sub u) : ∃ z ∈ (H u).L (u.length - (base u).deg k), ∀ a, form (ord z) a = a k := by
  have e (v) : integral u ((fun x => euler u x.1 * (base u).Z k x) * v) = ((base u).Z *ᵥ v) k := by simp [integral_apply, mulVec, dotProduct, mul_assoc]
  have m := compactConj_mem_word (mem_of_integral (d := u.length - (base u).deg k) (v := fun x => euler u x.1 * (base u).Z k x) fun j v m => by
    rw [e]; convert (base u).mem.1 m k using 2; ring)
  refine ⟨_, m, fun a => ?_⟩
  induction a using ord_induction with
  | add _ _ p q => simp only [map_add, p, q, Pi.add_apply]
  | mem _ v p => simp only [form_ord m p, weightConjugation_involutive, e, ord_apply]

theorem ord_ne_zero (p : v ∈ (H u).L d) (q : z ∈ (H u).L (u.length - d)) (ne : integral u (z * v) ≠ 0) : ord v ≠ 0 := fun h => by
  obtain ⟨c, e⟩ := forms_zero (by simpa using integral_mem (mul_mem_word q p rfl))
  have := form_ord (compactConj_mem_word q) p
  simp [h, e] at this; simp [e, ← this] at ne

namespace IsProj
variable (p : IsProj e) (q : IsProj e')

def part (e : Mat u u) (n : ℤ) : Submodule ℂ (Sub u → ℂ) := LinearMap.eqLocus (bar e) .id ⊓ LinearMap.eqLocus depth ((n : ℂ) • .id)

theorem mem_part : a ∈ part e n ↔ bar e a = a ∧ depth a = (n : ℂ) • a := .rfl

include p q in
theorem bar_mem (h : Deg m A) (f : e' * A * e = A * e) (k : a ∈ part e n) (eq : n - m = j := by omega) : bar A a ∈ part e' j := by
  obtain ⟨k, l⟩ := mem_part.1 k
  refine mem_part.2 ⟨?_, by simp [h.depth_bar, l, ← eq, sub_smul]⟩
  rw [← k, q.deg.bar_mul h, (q.deg.mul h rfl).bar_mul p.deg, f, h.bar_mul p.deg]

include p in
theorem ord_mem (m : v ∈ (H u).L d) (eq : u.length - 2 * d = n := by omega) : ord (e *ᵥ v) ∈ part e n :=
  mem_part.2 ⟨by rw [p.deg.bar_ord (p.hom.maps m), mulVec_mulVec, p.idem], by simp [depth_ord (p.hom.maps m), ← eq]⟩

@[simps -isSimp] def graded : Graded (Sub u → ℂ) where
  G := part e
  B := form
  L := bar (Λ u)
  mem m := p.bar_mem p (deg_Λ u) (by rw [← p.deg.comm, mul_assoc, p.idem]) m
  skew a b := by simp [(deg_Λ u).form_bar, adj_Λ]
  symm {n a} b m := by
    by_cases! z : ∀ k, a k = 0
    · simp [show a = 0 from funext z]
    obtain ⟨k, z⟩ := z
    simp [form_symm, ← depth_eq m.2 z, zpow_sub₀, _root_.zpow_mul]
  nondeg {n a} m h := funext fun k => by_contra fun ne => ne <| by
    obtain ⟨z, q, eq⟩ := exists_dual k
    have := depth_eq m.2 ne
    have := h _ (p.ord_mem q)
    rwa [← p.deg.bar_ord q, p.deg.form_bar, p.adj, (mem_part.1 m).1, eq] at this

theorem pow_bar (h : Deg m A) (k : ℕ) (a) : (q.graded.L ^ k) (bar A a) = bar A ((p.graded.L ^ k) a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Graded.L_pow, ← Graded.L_pow, ih]; simp only [graded_L, (deg_Λ _).bar_mul h, h.bar_mul (deg_Λ _), h.comm]

theorem bar_prim (h : Maps e e' 0 A) {k} (m : a ∈ p.graded.prim k) : bar A a ∈ q.graded.prim k :=
  (Graded.mem_prim _).2 ⟨p.bar_mem q h.deg (by rw [h.left]) m.1, by rw [p.pow_bar q h.deg, ((Graded.mem_prim _).1 m).2, map_zero]⟩

theorem Q_bar (h : Deg m A) {c : ℂ} (f : Soergel.adj A * A = c • e) (m : a ∈ part e n) (k) : q.graded.Q k (bar A a) = c * p.graded.Q k a := by
  simp [Graded.Q, graded_B, p.pow_bar q h, h.form_bar, h.adj.bar_mul h, f, ← p.pow_bar p p.deg, (mem_part.1 m).1]

theorem hodge_of_isometry (h : Maps e e' 0 A) (f : Soergel.adj A * A = e) (k : q.graded.Hodge) : p.graded.Hodge where
  hard n a m z := by
    rw [← (mem_part.1 m).1, ← f, ← h.deg.adj.bar_mul h.deg, k.hard n _ (p.bar_mem q h.deg (by rw [h.left]) m) (by rw [p.pow_bar q h.deg, z, map_zero]), map_zero]
  semi n a m := by simpa [p.Q_bar q h.deg (c := 1) (by simpa) m.1] using k.semi n _ (p.bar_prim q h m)

theorem one_prim : ord (e *ᵥ 1) ∈ p.graded.prim u.length := by
  have m : ord (e *ᵥ 1) ∈ p.graded.G u.length := p.ord_mem (const_mem_word one_mem_forms u)
  refine (Graded.mem_prim _).2 ⟨m, funext fun k => by_contra fun ne => ?_⟩
  have := depth_eq (Graded.pow_mem m _ rfl).2 ne
  obtain ⟨z, q, eq⟩ := exists_dual k
  obtain rfl : z = 0 := funext fun x => forms_neg (word_forms q x)
  simpa using eq 1

theorem exists_dot (s : C.Node) (a : Sub u → ℂ) : ∃ w, bar (dot s u) w = a := by
  induction a using ord_induction with
  | add _ _ p q => exact (bar (dot s u)).range.add_mem p q
  | mem _ v m => exact ⟨_, (deg_dot.bar_ord ((Same.word Node.aff s u).symm.mem.1 (Obj.up_mem _ m))).trans (by simp [dot_mulVec])⟩

theorem rootDotMorphism_injective (s : C.Node) : Function.Injective (bar (rootDotMorphism s u)) := fun a b h => funext fun k => by
  obtain ⟨z, -, eq⟩ := exists_dual k
  obtain ⟨w, e⟩ := exists_dot s (ord z)
  rw [← eq a, ← eq b, ← e, deg_dot.form_bar, deg_dot.form_bar, adj_dot, h]

theorem bar_dot_rootDotMorphism (a) : bar (dot s u) (bar (rootDotMorphism s u) a) = 0 := by rw [deg_dot.bar_mul deg_rootDotMorphism, dot_rootDotMorphism, Deg.one.bar_left (root_mem _)]

@[simps] def fibration (s : C.Node) : Fibration (p.wh s).graded p.graded where
  p := bar (dot s u)
  i := bar (rootDotMorphism s u)
  p_mem m := (p.wh s).bar_mem p deg_dot (by rw [← dot_whisker, Matrix.mul_assoc, (p.wh s).idem]) m
  i_mem m := p.bar_mem (p.wh s) deg_rootDotMorphism (by rw [wh_mul_rootDotMorphism, Matrix.mul_assoc, p.idem]) m
  p_L w := ((p.wh s).pow_bar p deg_dot 1 w).symm
  L_i := p.pow_bar (p.wh s) deg_rootDotMorphism 1
  p_i := bar_dot_rootDotMorphism
  left a w := by simp [graded_B, deg_rootDotMorphism.form_bar, adj_rootDotMorphism]
  right w a := by simp [graded_B, deg_dot.form_bar, adj_dot]
  inj := (map_eq_zero_iff _ (rootDotMorphism_injective s)).1
  exact {n w} m z := by
    have : (bar (rootDotMorphism s u)).range = (bar (dot s u)).ker := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨a, rfl⟩; exact bar_dot_rootDotMorphism a) <| by
      have := (bar (dot s u)).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (exists_dot s)] at this
      simp [LinearMap.finrank_range_of_inj (rootDotMorphism_injective s), ← Fintype.card_congr Sub.cons] at this ⊢; omega
    obtain ⟨a, rfl⟩ := this.ge z
    obtain ⟨f, g⟩ := mem_part.1 m
    rw [(p.wh s).deg.bar_mul deg_rootDotMorphism, wh_mul_rootDotMorphism, ← deg_rootDotMorphism.bar_mul p.deg] at f
    rw [deg_rootDotMorphism.depth_bar, ← map_smul] at g
    exact ⟨a, mem_part.2 ⟨rootDotMorphism_injective s f, by simpa [add_smul, sub_eq_iff_eq_add] using rootDotMorphism_injective s g⟩, rfl⟩

end IsProj
end ArthurParameters.Soergel
