import Mathlib
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Kinds
open PowerSeries
variable {α β : Type} [Fintype α] [DecidableEq α]

theorem exists_rel_field {L : Type} [Field L] (N : Matrix β α L) (h : ∀ ρ : α → β, (N.submatrix ρ id).det = 0) : ∃ v ≠ 0, N *ᵥ v = 0 := by
  have : Submodule.span L (Set.range N.row) ≠ ⊤ := fun top => by
    obtain ⟨κ, a, -, s, l⟩ := exists_linearIndependent' L N.row
    have e := (Pi.basisFun L α).indexEquiv (.mk l (s.trans top).ge)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit (A := N.submatrix (a ∘ e) id) |>.1
      (l.comp e e.injective))).ne_zero (h _)
  obtain ⟨f, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ this.lt_top
  obtain ⟨v, rfl⟩ := (dotProductEquiv L α).surjective f
  exact ⟨v, fun e => n (by rw [e, map_zero]), funext fun i => (dotProduct_comm ..).trans (k (Submodule.subset_span ⟨i, rfl⟩))⟩

theorem exists_rel {A : Type} [CommRing A] [IsDomain A] [ValuationRing A] (N : Matrix β α A) (h : ∀ ρ : α → β, (N.submatrix ρ id).det = 0) :
    ∃ v i, v i = 1 ∧ N *ᵥ v = 0 := by
  have inj := IsFractionRing.injective A (FractionRing A)
  obtain ⟨v, n, e⟩ := exists_rel_field (N.map (algebraMap A (FractionRing A))) fun ρ =>
    (RingHom.map_det (algebraMap A (FractionRing A)) (N.submatrix ρ id)).symm.trans (by rw [h, map_zero])
  obtain ⟨j, n⟩ := Function.ne_iff.1 n
  have : Nonempty α := ⟨j⟩
  obtain ⟨i, m⟩ := Finite.exists_max fun i => ValuationRing.valuation A (FractionRing A) (v i)
  have n : v i ≠ 0 := fun e => n (by simpa [e] using m j)
  choose w hw using fun j => (ValuationRing.mem_integer_iff A _ (v j / v i)).1 (by
    rw [Valuation.mem_integer_iff, map_div₀]; exact div_le_one_of_le₀ (m j) zero_le)
  refine ⟨w, i, inj (by simp [hw, n]), funext fun k => inj ?_⟩
  have : ∑ j, algebraMap A _ (N k j) * v j = 0 := congrFun e k
  simp [Matrix.mulVec, dotProduct, hw, ← mul_div_assoc, ← Finset.sum_div, this]

theorem exists_rel_curve {R C ι : Type} [CommRing R] [Field C] (f : ι → R →+* C) (dense : ∀ r, (∀ i, f i r = 0) → r = 0) (j : R →+* C⟦X⟧)
    (d : Matrix β α R) (u : β → R) (h : ∀ i, ∃ y, d.map (f i) *ᵥ y = f i ∘ u) {o : ℕ} {u' : β → C⟦X⟧} (e : ∀ k, j (u k) = X ^ o * u' k) :
    ∃ (a : C⟦X⟧) (b : α → C⟦X⟧), (a = 1 ∨ ∃ i, b i = 1) ∧ ∀ k, a * u' k + ∑ i, j (d k i) * b i = 0 := by
  obtain ⟨v, i, one, z⟩ := exists_rel (.of fun k (i : Option α) => i.elim (u' k) (j <| d k ·)) fun ρ => by
    have : (Matrix.of fun k (i : Option α) => i.elim (u (ρ k)) (d (ρ k))).det = 0 := dense _ fun i => by
      obtain ⟨y, h⟩ := h i
      rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨(·.elim (-1) y), Function.ne_iff.2 ⟨none, by simp⟩, funext fun k => ?_⟩
      have : ∑ l, f i (d (ρ k) l) * y l = f i (u (ρ k)) := congrFun h (ρ k)
      simp [Matrix.mulVec, dotProduct, this]
    replace := congrArg j this
    rw [RingHom.map_det, map_zero] at this
    refine (mul_eq_zero.1 ((Matrix.det_mul_row (·.elim (X ^ o) 1) _).symm.trans (.trans ?_ this))).resolve_left (by simp [X_ne_zero])
    exact congrArg _ (Matrix.ext fun k i => by cases i <;> simp [e])
  exact ⟨v none, (v <| some ·), Option.exists (p := (v · = 1)).1 ⟨i, one⟩, fun k => by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun z k⟩

def MaxNormDualNumber (C : Type) : Type := DualNumber C

namespace MaxNormDualNumber
variable {C k : Type} [NormedField C] [IsUltrametricDist C] [NormedField k] [NormedAlgebra k C]

instance instCommRing : CommRing (MaxNormDualNumber C) := inferInstanceAs (CommRing (DualNumber C))
instance instMetricSpace : MetricSpace (MaxNormDualNumber C) := inferInstanceAs (MetricSpace (C × C))
instance : Norm (MaxNormDualNumber C) := inferInstanceAs (Norm (C × C))
instance instNormedCommRing : NormedCommRing (MaxNormDualNumber C) where
  mul_comm := mul_comm
  dist_eq := NormedRing.dist_eq (α := C × C)
  norm_mul_le := fun (x y : C × C) => max_le (norm_mul_le_of_le (norm_fst_le x) (norm_fst_le y))
    ((IsUltrametricDist.norm_add_le_max (x.1 * y.2) (x.2 * y.1)).trans
      (max_le (norm_mul_le_of_le (norm_fst_le x) (norm_snd_le y)) (norm_mul_le_of_le (norm_snd_le x) (norm_fst_le y))))
instance instNormedAlgebra : NormedAlgebra k (MaxNormDualNumber C) where
  toAlgebra := inferInstanceAs (Algebra k (DualNumber C))
  norm_smul_le := fun a (x : C × C) => norm_smul_le a x
instance : NormOneClass (MaxNormDualNumber C) := ⟨show ‖((1, 0) : C × C)‖ = 1 by simp⟩
instance : IsUltrametricDist (MaxNormDualNumber C) := ⟨fun (x y z : C × C) =>
  (max_le_max (dist_triangle_max x.1 y.1 z.1) (dist_triangle_max x.2 y.2 z.2)).trans_eq (max_max_max_comm ..)⟩
instance instCompleteSpace [CompleteSpace C] : CompleteSpace (MaxNormDualNumber C) := (inferInstance : CompleteSpace (C × C))
instance instFinite : Module.Finite C (MaxNormDualNumber C) := (inferInstance : Module.Finite C (C × C))

variable (C) in
def ε : MaxNormDualNumber C := DualNumber.eps
def re : MaxNormDualNumber C →ₐ[C] C := TrivSqZeroExt.fstHom C C C
def im : MaxNormDualNumber C →ₗ[C] C := TrivSqZeroExt.sndHom C C

theorem tower (a : k) : algebraMap C (MaxNormDualNumber C) (algebraMap k C a) = algebraMap k _ a := rfl
theorem continuous_re : Continuous (re (C := C)) := continuous_fst
@[simp] theorem ε_sq : ε C * ε C = 0 := DualNumber.eps_mul_eps
@[simp] theorem re_ε : re (ε C) = 0 := rfl
@[simp] theorem im_ε : im (ε C) = 1 := rfl
@[simp] theorem im_one : im (1 : MaxNormDualNumber C) = 0 := rfl
theorem eq (x : MaxNormDualNumber C) : x = re x • 1 + im x • ε C :=
  (fun x : DualNumber C => (by ext <;> simp : x = x.fst • 1 + x.snd • DualNumber.eps)) x

def q : C⟦X⟧ →+* MaxNormDualNumber C where
  toFun x := algebraMap C _ x.constantCoeff + algebraMap C _ (x.coeff 1) * ε C
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; ring
  map_mul' x y := by
    simp only [coeff_one_mul, map_add, map_mul]
    linear_combination -(algebraMap C (MaxNormDualNumber C) (x.coeff 1) * algebraMap C _ (y.coeff 1)) * ε_sq (C := C)

theorem q_apply (x : C⟦X⟧) : q x = algebraMap C _ x.constantCoeff + algebraMap C _ (x.coeff 1) * ε C := rfl
theorem ε_q (x : C⟦X⟧) : ε C * q x = ε C * algebraMap C _ x.constantCoeff := by
  rw [q_apply]; linear_combination algebraMap C (MaxNormDualNumber C) (x.coeff 1) * ε_sq (C := C)

omit [DecidableEq α] in
theorem exists_eq (d : Matrix β α (MaxNormDualNumber C)) (H : ∀ b, d *ᵥ b = 0 → ε C • b = 0) {a : MaxNormDualNumber C} {b : α → MaxNormDualNumber C} {u : β → MaxNormDualNumber C}
    (one : a = 1 ∨ ∃ i, b i = 1) (e : a • u + d *ᵥ b = 0) : ∃ y, d *ᵥ y = ε C • u := by
  obtain ⟨c, h⟩ : ∃ c, c * a = ε C := by
    by_cases h : re a = 0
    · by_cases k : im a = 0
      · obtain rfl : a = 0 := by simpa [h, k] using eq a
        obtain o | ⟨i, o⟩ := one
        · simpa using congrArg re o
        · simpa [o] using congrArg (im <| · i) (H b (by simpa using e))
      · exact ⟨(im a)⁻¹ • 1, (congrArg _ (eq a)).trans (by simp [h, k])⟩
    · exact ⟨(re a)⁻¹ • ε C, (congrArg _ (eq a)).trans (by simp [h, mul_add])⟩
  exact ⟨-c • b, by rw [Matrix.mulVec_smul, eq_neg_of_add_eq_zero_right e, neg_smul_neg, smul_smul, h]⟩

end MaxNormDualNumber
end ArtinAllFields.EF.LocalAtP.Kinds
