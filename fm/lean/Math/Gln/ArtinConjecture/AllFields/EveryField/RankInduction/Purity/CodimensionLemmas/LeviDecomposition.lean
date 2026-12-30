import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.DiagonalBlocks
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas
open Gal Matrix
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')

section
variable {t : Fin n → R} (j : Fin n) {x y z : Mat n R}

def lev : Mat n R →ₗ[R] Mat n R where
  toFun y := .of fun i k => if (i.1 ≤ j.1 ↔ k.1 ≤ j.1) then y i k else 0
  map_add' _ _ := by ext; simp [ite_add_zero]
  map_smul' _ _ := by ext; simp

def Off (s : Bool) (i k : Fin (n + 1)) : Prop := if s then k.1 ≤ j.1 ∧ j.1 < i.1 else i.1 ≤ j.1 ∧ j.1 < k.1
def IsParabolicMatrix (s : Bool) (y : Mat n R) : Prop := ∀ i k, Off j s i k → y i k = 0

variable {j}
theorem lev_apply (i k) : lev j y i k = if (i.1 ≤ j.1 ↔ k.1 ≤ j.1) then y i k else 0 := rfl
@[simp] theorem lev_one : lev j (1 : Mat n R) = 1 := by ext i k; simp only [lev_apply, one_apply]; grind
@[simp] theorem lev_lev : lev j (lev j y) = lev j y := by ext; simp +contextual [lev_apply]
theorem map_lev : (lev j y).map φ = lev j (y.map φ) := by ext; simp [lev_apply, apply_ite φ]
theorem sumElement_y (g : El n R) : (sumElement j g).y = lev j g.y := by ext; simp [sumElement, Across, lev_apply]; grind
theorem sumElement_e (g : El n R) (i) : (sumElement j g).e i = if i = j then 0 else g.e i := by simp [sumElement, Fin.ext_iff]
theorem map_sumElement (g : El n R) : (sumElement j g).map φ = sumElement j (g.map φ) := El.ext (by simp [sumElement_y, map_lev]) (by ext; simp [sumElement_e, apply_ite φ])

theorem para_of_lev_eq {s} (h : lev j y = y) : IsParabolicMatrix j s y := fun i k o => by rw [← h, lev_apply, if_neg]; grind [Off]
theorem IsParabolicMatrix.mul {s} (a : IsParabolicMatrix j s x) (b : IsParabolicMatrix j s y) : IsParabolicMatrix j s (triangularAlgebraMul t x y) := fun i k o => (orderMul_apply ..).trans <| Finset.sum_eq_zero fun m _ => by
  rcases show Off j s i m ∨ Off j s m k by grind [Off] with h | h
  exacts [by simp [a _ _ h], by simp [b _ _ h]]

theorem IsParabolicMatrix.defect {s} (a : IsParabolicMatrix j s x) (b : IsParabolicMatrix j s y) : defect t j x y = 0 := by
  have : Gal.cross t j x y = 0 := Matrix.ext fun i k => by
    rw [Gal.cross, of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    cases s
    exacts [by rw [b m k ⟨not_lt.1 m.2, k.2⟩, mul_zero], by rw [a i m ⟨not_lt.1 m.2, i.2⟩]; simp]
  rw [Gal.defect, this, detDifferenceQuotient]
  generalize Gal.blk t j x * _ = M
  rw [show of _ = Polynomial.C.mapMatrix M by ext1; simp, ← RingHom.map_det, Polynomial.divX_C, Polynomial.eval_zero]

theorem omul_update_of_lev_eq (h : lev j x = x ∨ lev j y = y) (r) : triangularAlgebraMul t x y = triangularAlgebraMul (Function.update t j r) x y := Matrix.ext fun i k => by
  simp only [orderMul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases c : m.1 ≤ j.1 ∧ j.1 < i.1 ∧ j.1 < k.1 ∨ j.1 < m.1 ∧ i.1 ≤ j.1 ∧ k.1 ≤ j.1
  · rcases h with h | h <;> rw [← h, lev_apply, if_neg (by omega)] <;> simp
  · exact congrArg (· * _ * _) (Finset.prod_congr rfl fun l _ => ite_congr rfl (fun e => (Function.update_of_ne (by rintro rfl; exact c e) ..).symm) fun _ => rfl)

variable (h : t j = 0)
include h
theorem cst_zero {i m k : Fin (n + 1)} (a : ¬ (i.1 ≤ j.1 ↔ m.1 ≤ j.1)) (b : ¬ (m.1 ≤ j.1 ↔ k.1 ≤ j.1)) : cst t i m k = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) ((if_pos (by omega)).trans h)

theorem lev_mul (x y) : lev j (triangularAlgebraMul t x y) = triangularAlgebraMul t (lev j x) (lev j y) := Matrix.ext fun i k => by
  simp only [lev_apply, orderMul_apply]
  split_ifs
  exacts [Finset.sum_congr rfl fun m _ => by have := cst_zero h (i := i) (m := m) (k := k); grind, (Finset.sum_eq_zero fun m _ => by grind).symm]

theorem uni_mul (a : lev j x = 1) (b : lev j y = 1) : triangularAlgebraMul t x y = x + y - 1 := by
  obtain ⟨x, rfl⟩ := add_left_surjective 1 x; obtain ⟨y, rfl⟩ := add_left_surjective 1 y
  simp only [map_add, lev_one, add_eq_left, ← Matrix.ext_iff, lev_apply, Matrix.zero_apply] at a b
  have : triangularAlgebraMul t x y = 0 := Matrix.ext fun i k => (orderMul_apply ..).trans <| Finset.sum_eq_zero fun m _ => by
    have := cst_zero h (i := i) (m := m) (k := k); specialize a i m; specialize b m k; grind
  simp only [orderMul_add, add_orderMul, one_orderMul, orderMul_one, this]; abel

theorem tl_toMat_lev (m y) : Summands₂.tl m (toMat t (lev j y)) = Summands₂.tl m (toMat t y) := by
  have e (y) := twoBlockTriangular_det ((toMat t y).submatrix (Subtype.val (p := fun i => m ≤ i.1)) Subtype.val) (·.1.1 ≤ j.1) fun i a k b => by
    simp [toMat_apply, wt_update t ⟨b, not_le.1 a⟩, h]
  rw [Summands₂.tl, Summands₂.tl, e, e]
  refine congrArg₂ (det · * det ·) ?_ ?_ <;> ext ⟨i, a⟩ ⟨k, b⟩ <;> exact congrArg (wt t i k * ·) (if_pos (by tauto))

theorem minor_lev (i y) : minor t i (lev j y) = minor t i y := by simp only [Summands₂.minor_eq, tl_toMat_lev h]
theorem minor_mul (x y) : minor t j (triangularAlgebraMul t x y) = minor t j x * minor t j y := by simp [minor_algebraMul_eq_mul_add_defect, h]

theorem defect_lev {i} (ne : i ≠ j) (x y : El n R) : defect t i (lev j x.y) (lev j y.y) = defect t i x.y y.y := by
  obtain ⟨D, _, _, f, s, nz, e, -, su⟩ := exists_generic t
  obtain ⟨s, z, nz, rfl⟩ : ∃ s : Fin n → D, s j = 0 ∧ s i ≠ 0 ∧ f ∘ s = t := ⟨Function.update s j 0, by simp [ne, nz, Function.comp_update, e, h]⟩
  obtain ⟨x, rfl⟩ := su x; obtain ⟨y, rfl⟩ := su y
  simp only [El.map_y, ← map_lev, ← map_defect]
  have := minor_lev z i (triangularAlgebraMul s x.y y.y)
  rw [lev_mul z] at this
  exact congrArg f (by simpa [minor_algebraMul_eq_mul_add_defect, minor_lev z, nz] using this)

theorem sumElement_mul (a b) : sumElement j (groupLaw₂ t a b) = groupLaw₂ t (sumElement j a) (sumElement j b) := El.ext (by simp [sumElement_y, lev_mul h]) <| funext fun i => by
  by_cases e : i = j
  · simp [groupLaw₂, sumElement_e, sumElement_y, e, (para_of_lev_eq (s := true) (lev_lev (j := j) (y := a.y))).defect (para_of_lev_eq lev_lev)]
  · simp [groupLaw₂, sumElement_e, sumElement_y, e, minor_lev h, defect_lev h e]

theorem sumElement_a (g i) : (sumElement j g).a t i = g.a t i := by by_cases e : i = j <;> simp [El.a, sumElement_y, sumElement_e, minor_lev h, e, h]
end

variable (n) (f : Bool)
def edge : Fin (n + 1) := bif f then .last n else 0
def tip : Fin (n + 2) := bif f then .last _ else 0
variable {n}
def rest (i : Fin (n + 1)) : Fin (n + 2) := (tip n f).succAbove i

theorem vals (i : Fin (n + 1)) : if f then (edge n f).1 = n ∧ (tip n f).1 = n + 1 ∧ (rest f i).1 = i.1 else (edge n f).1 = 0 ∧ (tip n f).1 = 0 ∧ (rest f i).1 = i.1 + 1 := by
  cases f <;> simp [edge, tip, rest]

theorem forall_iff_tip_and_rest {P : Fin (n + 2) → Prop} : (∀ i, P i) ↔ P (tip n f) ∧ ∀ i, P (rest f i) := Fin.forall_iff_succAbove _
theorem sum_eq_tip_add_sum_rest (a : Fin (n + 2) → R) : ∑ i, a i = a (tip n f) + ∑ i, a (rest f i) := Fin.sum_univ_succAbove ..
@[simp] theorem tip_le_edge_iff : (tip n f).1 ≤ (edge n f).1 ↔ ¬ f := by have := vals (n := n) f 0; grind
@[simp] theorem rest_le (i : Fin (n + 1)) : (rest f i).1 ≤ (edge n f).1 ↔ f := by have := vals f i; grind

variable (t : Fin (n + 1) → R) {x y z z' : Mat (n + 1) R}

def co : Mat (n + 1) R →ₗ[R] Bool → Fin (n + 1) → R :=
  (.pi fun s => .pi fun i => if s = f then entryLinearMap R R (tip n f) (rest f i) else entryLinearMap R R (rest f i) (tip n f)) ∘ₗ toMatLin (Function.update t (edge n f) 1)

theorem co_apply (s i) : co f t y s i =
    if s = f then toMat (Function.update t (edge n f) 1) y (tip n f) (rest f i) else toMat (Function.update t (edge n f) 1) y (rest f i) (tip n f) := by
  simp only [co, LinearMap.comp_apply, LinearMap.pi_apply]; split_ifs <;> rfl

def body (y : Mat (n + 1) R) : Mat n R := (toMat t y).submatrix (rest f) (rest f)
def act (z z' : Mat (n + 1) R) (s : Bool) : Mat n R := if s = f then z (tip n f) (tip n f) • (body f t z')ᵀ else z' (tip n f) (tip n f) • body f t z
def uni (b : Bool → Fin (n + 1) → R) : Mat (n + 1) R := Classical.epsilon fun y => lev (edge n f) y = 1 ∧ co f t y = b

structure IsInnerParameter : Prop where
  zero : t (edge n f) = 0
  unit : ∀ i ≠ edge n f, IsUnit (t i)

variable {f t}
theorem map_act (s) : (act f t z z' s).map φ = act f (φ ∘ t) (z.map φ) (z'.map φ) s := by ext; by_cases e : s = f <;> simp [act, e, body, toMat_apply, map_wt]
theorem body_lev : body f t (lev (edge n f) y) = body f t y := by ext; simp [body, toMat_apply, lev_apply]
theorem co_one : co f t 1 = 0 := by rw [← lev_one (j := edge n f)]; ext; simp [co_apply, toMat_apply, lev_apply, -lev_one]
theorem act_one (s) : act f t 1 1 s = 1 := by simp [act, body, submatrix_one (rest f) (tip n f).succAbove_right_injective]

theorem body_mul (h : t (edge n f) = 0) (x y) : body f t (triangularAlgebraMul t x y) = body f t x * body f t y ∧
    triangularAlgebraMul t x y (tip n f) (tip n f) = x (tip n f) (tip n f) * y (tip n f) (tip n f) := by
  refine ⟨?_, (if_pos .rfl).symm.trans ((congrFun₂ (lev_mul h x y) _ _).trans (by simp [orderMul_apply, sum_eq_tip_add_sum_rest f, lev_apply]))⟩
  rw [← body_lev, lev_mul h, body, toMat_orderMul]; ext; simp [Matrix.mul_apply, sum_eq_tip_add_sum_rest f, body, toMat_apply, lev_apply]

theorem co_conj (a : lev (edge n f) z = z) (b : lev (edge n f) z' = z') (s) : co f t (triangularAlgebraMul t (triangularAlgebraMul t z y) z') s = act f t z z' s *ᵥ co f t y s := by
  have w (i k) : wt (Function.update t (edge n f) 1) (rest f i) (rest f k) = wt t (rest f i) (rest f k) :=
    Finset.prod_congr rfl fun l _ => ite_congr rfl (fun e => Function.update_of_ne (by rintro rfl; exact e.2.not_ge (by simpa using e.1)) ..) fun _ => rfl
  ext i
  rw [omul_update_of_lev_eq (.inr b) 1, omul_update_of_lev_eq (t := t) (.inl a) 1, co_apply, toMat_orderMul, toMat_orderMul]
  conv_lhs => rw [← a, ← b]
  by_cases e : s = f <;> simp [e, act, body, mulVec, dotProduct, co_apply, Matrix.mul_apply, sum_eq_tip_add_sum_rest f, toMat_apply, lev_apply, w, Finset.sum_mul] <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

namespace IsInnerParameter
variable (h : IsInnerParameter f t)
include h
theorem wt_unit (i k) : IsUnit (wt (Function.update t (edge n f) 1) i k) := IsUnit.prod_iff.2 fun l _ => by
  split_ifs; swap; · simp
  by_cases e : l = edge n f; exacts [by simp [e], by simpa [e] using h.unit l e]

theorem ext (a : lev (edge n f) x = lev (edge n f) y) (b : co f t x = co f t y) : x = y := by
  have c := congrFun₂ b f; replace b := congrFun₂ b !f
  simp only [co_apply, if_true, Bool.not_eq_self, if_false, toMat_apply, (h.wt_unit _ _).mul_right_inj] at b c
  simpa [← Matrix.ext_iff, forall_iff_tip_and_rest f, lev_apply, b, c] using a

theorem uni_spec (b) : lev (edge n f) (uni f t b) = 1 ∧ co f t (uni f t b) = b := by
  refine Classical.epsilon_spec (p := fun y => lev (edge n f) y = 1 ∧ co f t y = b) ?_
  have ex {X : Type} (a : X) (b : Fin (n + 1) → X) : ∃ c : Fin (n + 2) → X, c (tip n f) = a ∧ ∀ i, c (rest f i) = b i := ⟨(tip n f).insertNth a b, by simp [rest]⟩
  choose I e e' using @ex
  refine ⟨1 + .of fun i k => Ring.inverse (wt (Function.update t (edge n f) 1) i k) * I (I 0 (b f)) (fun i => I (b (!f) i) 0) i k, ?_, ?_⟩
  · simp [← Matrix.ext_iff, forall_iff_tip_and_rest f, lev_apply, e, e']
  rw [map_add, co_one, zero_add]; ext s i
  simp only [co_apply, toMat_apply, of_apply, Ring.mul_inverse_cancel_left _ _ (h.wt_unit _ _), e, e']
  cases s <;> cases f <;> rfl

theorem uni_co (a : lev (edge n f) y = 1) : uni f t (co f t y) = y := h.ext ((h.uni_spec _).1.trans a.symm) (h.uni_spec _).2
theorem uni_zero : uni f t 0 = 1 := co_one (f := f) (t := t) ▸ h.uni_co lev_one
theorem uni_neg (b) : 1 + 1 - uni f t b = uni f t (-b) := by apply h.ext <;> simp [h.uni_spec, co_one]
theorem uni_add (a b) : triangularAlgebraMul t (uni f t a) (uni f t b) = uni f t (a + b) := by
  rw [uni_mul h.zero (h.uni_spec a).1 (h.uni_spec b).1]; apply h.ext <;> simp [h.uni_spec, co_one]

theorem map_uni (b) : (uni f t b).map φ = uni f (φ ∘ t) fun s i => φ (b s i) := by
  have k : IsInnerParameter f (φ ∘ t) := ⟨by simp [h.zero], fun i e => (h.unit i e).map φ⟩
  refine k.ext (by simp [← map_lev, h.uni_spec, k.uni_spec]) ?_
  conv_rhs => rw [(k.uni_spec _).2, ← (h.uni_spec b).2]
  ext; simp [co_apply, apply_ite φ, toMat_apply, map_wt, Function.comp_update]

theorem para_edge_iff_co_eq_zero {s} : IsParabolicMatrix (edge n f) s y ↔ co f t y s = 0 := by
  simp only [IsParabolicMatrix, Off, forall_iff_tip_and_rest f, ← not_le, tip_le_edge_iff, rest_le, funext_iff, co_apply]
  cases s <;> cases f <;> simp [toMat_apply, (h.wt_unit _ _).mul_right_eq_zero]

end ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas.IsInnerParameter
