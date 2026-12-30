import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.FiniteRankTrace
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.PrincipalParts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.Tate
open WithZero Module Place
open Algebra (lmul)

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def bracket (x : F) (e : End k F) : End k F := lmul k F x * e - e * lmul k F x

@[simp] theorem bracket_apply (x : F) (e : End k F) (f : F) : bracket x e f = x * e f - e (x * f) := rfl

theorem trace_bracket_congr {e e' : End k F} (h : (e - e').HasFiniteRange) (x f : F) :
    finiteRankTrace (bracket x e * lmul k F f) = finiteRankTrace (bracket x e' * lmul k F f) := by
  have := finiteRankTrace_mul_comm (h.comp_right (lmul k F f)) (lmul k F x)
  rw [← sub_eq_zero, ← sub_eq_zero.2 this.symm, ← map_sub, ← map_sub]
  congr 1
  ext y
  simp [mul_left_comm f x, mul_sub, sub_sub_sub_comm]

variable [IsFunctionField k F] [IsAlgClosed k] (T : Set (Place k F))

def regularOn : Submodule k F := ⨅ v ∈ T, v.stalk 0

omit [IsAlgClosed k] in
variable {T} in
theorem mem_regularOn {f : F} : f ∈ regularOn T ↔ ∀ v ∈ T, f ∈ v.ring := by
  simp [regularOn, mem_stalk_zero]

theorem exists_codisjoint : ∃ D : Divisor k F, Codisjoint (⨅ v ∉ T, v.stalk (D v)) (regularOn T) := by
  classical
  by_cases! hT : ∀ w, w ∈ T
  · exact ⟨0, by simp [hT]⟩
  obtain ⟨w, hw⟩ := hT
  obtain ⟨n, hn⟩ := exists_solvable_single_eq_top w
  refine ⟨.single w n, Submodule.codisjoint_iff_exists_add_eq.2 fun f => ?_⟩
  obtain ⟨h, hh⟩ := Submodule.eq_top_iff'.1 hn
    (.indicator {v ∈ (principalDivisor k f).support | v ∈ T} fun _ _ => f)
  simp only [regularOn, Submodule.mem_iInf]
  refine ⟨h, f - h, fun v hv => by simpa [hv] using hh v, fun v hv => ?_, by simp⟩
  have hvw : v ≠ w := ne_of_mem_of_not_mem hv hw
  by_cases h0 : v.ord f = 0
  · exact sub_mem (mem_stalk_of_le (by simp [h0])) (by simpa [h0, hvw] using hh v)
  · exact sub_mem_comm_iff.1 (by simpa [h0, hv, hvw] using hh v)

theorem exists_polarPart : ∃ e : End k F, (∀ f, e f - f ∈ regularOn T) ∧
    (∀ f ∈ regularOn T, e f = 0) ∧
      ∃ D : Divisor k F, ∀ f v, e f - T.indicator 1 v * f ∈ v.stalk (D v) := by
  obtain ⟨D, hD⟩ := exists_codisjoint T
  obtain ⟨W, hWD, hW⟩ := hD.exists_isCompl
  have h f := sub_mem_comm_iff.1 (Submodule.sub_projection_mem hW f)
  refine ⟨_, h, fun f => (Submodule.projection_apply_eq_zero_iff hW).2, D ⊔ 0, fun f v => ?_⟩
  by_cases hv : v ∈ T
  · exact v.stalk_mono le_sup_right (by simpa [hv, mem_stalk_zero] using mem_regularOn.1 (h f) v hv)
  · exact v.stalk_mono le_sup_left
      (by simpa [hv] using le_iInf₂_iff.1 hWD v hv (Submodule.projection_apply_mem hW f))

def polarPart : End k F := (exists_polarPart T).choose

theorem polarPart_sub_mem (f : F) : polarPart T f - f ∈ regularOn T :=
  (exists_polarPart T).choose_spec.1 f

variable {T} in
theorem polarPart_eq_zero {f : F} (hf : ∀ v ∈ T, f ∈ v.ring) : polarPart T f = 0 :=
  (exists_polarPart T).choose_spec.2.1 f (mem_regularOn.2 hf)

theorem polarPart_bounded :
    ∃ D : Divisor k F, ∀ f v, polarPart T f - T.indicator 1 v * f ∈ v.stalk (D v) :=
  (exists_polarPart T).choose_spec.2.2

theorem hasFiniteRange_bracket (x : F) : (bracket x (polarPart T)).HasFiniteRange := by
  obtain ⟨D, hD⟩ := polarPart_bounded T
  refine hasFiniteRange_of_mem (sections ((-principalDivisor k x + D) ⊔ D)) fun f v => mem_stalk.1 ?_
  rw [bracket_apply, ← sub_sub_sub_cancel_right _ _ (x * (T.indicator 1 v * f)), ← mul_sub,
    mul_left_comm]
  exact sub_mem (v.stalk_mono le_sup_left (mul_mem_stalk (mem_stalk_of_le le_rfl) (hD f v)))
    (v.stalk_mono le_sup_right (hD (x * f) v))

variable {T} in
theorem bracket_mem {v : Place k F} (hv : v ∈ T) {x : F} (hx : x ∈ v.ring) (f : F) :
    bracket x (polarPart T) f ∈ v.ring := by
  have h f := mem_regularOn.1 (polarPart_sub_mem T f) v hv
  simpa [mul_sub] using sub_mem (mul_mem hx (h f)) (h (x * f))

def residueOn : F →ₗ[k] F →ₗ[k] k :=
  ((LinearMap.mul k (End k F)).compl₁₂
    ((.mulRight k (polarPart T) - .mulLeft k (polarPart T)) ∘ₗ (lmul k F).toLinearMap)
    (lmul k F).toLinearMap).compr₂ finiteRankTrace

theorem residueOn_apply (x f : F) :
    residueOn T x f = finiteRankTrace (bracket x (polarPart T) * lmul k F f) := rfl

theorem residueOn_mul (x y f : F) :
    residueOn T (x * y) f = residueOn T y (f * x) + residueOn T x (f * y) := by
  have : (bracket y (polarPart T) * lmul k F f).HasFiniteRange :=
    (hasFiniteRange_bracket T y).comp_right _
  simp only [residueOn_apply]
  rw [map_mul (lmul k F) f x, ← mul_assoc, finiteRankTrace_mul_comm this, ← map_add]
  congr 1
  ext z
  simp [mul_sub, mul_assoc, mul_left_comm f y]

theorem residueOn_one (x : F) : residueOn T x 1 = 0 := by
  have he f : polarPart T (polarPart T f) = polarPart T f := by
    simpa [sub_eq_zero] using polarPart_eq_zero (mem_regularOn.1 (polarPart_sub_mem T f))
  have hc := hasFiniteRange_bracket T x
  have : bracket x (polarPart T) * lmul k F 1 =
      bracket x (polarPart T) ∘ₗ polarPart T + polarPart T ∘ₗ bracket x (polarPart T) := by
    ext
    simp [he]
  rw [residueOn_apply, this, map_add, finiteRankTrace_eq_zero (hc.comp_right _) (by simp [he]),
    finiteRankTrace_eq_zero (hc.comp_left _) (by simp [he]), add_zero]

variable {T} in
theorem residueOn_eq_zero {x f : F} (hx : ∀ v ∈ T, x ∈ v.ring) (hf : ∀ v ∈ T, f ∈ v.ring) :
    residueOn T x f = 0 := by
  have (h) (hh : ∀ v ∈ T, h ∈ v.ring) : bracket x (polarPart T) h = 0 := by
    simp [polarPart_eq_zero hh, polarPart_eq_zero fun v hv => mul_mem (hx v hv) (hh v hv)]
  exact finiteRankTrace_eq_zero ((hasFiniteRange_bracket T x).comp_right (lmul k F f)) fun y =>
    this _ fun v hv => mul_mem (hf v hv) (bracket_mem hv (hx v hv) _)

theorem residueOn_univ (x f : F) : residueOn (k := k) .univ x f = 0 := by
  obtain ⟨D, hD⟩ := polarPart_bounded (.univ : Set (Place k F))
  rw [residueOn_apply, trace_bracket_congr (e' := 1)
    (hasFiniteRange_of_mem (sections D) fun f v => mem_stalk.1 (by simpa using hD f v))]
  simp [bracket]

variable {T} in
theorem residueOn_union {T' : Set (Place k F)} (h : Disjoint T T') (x f : F) :
    residueOn (T ∪ T') x f = residueOn T x f + residueOn T' x f := by
  choose D hD using polarPart_bounded (k := k) (F := F)
  have : (polarPart (T ∪ T') - (polarPart T + polarPart T')).HasFiniteRange := by
    refine hasFiniteRange_of_mem (sections (D (T ∪ T') ⊔ (D T ⊔ D T'))) fun f v => mem_stalk.1 ?_
    have := add_mem (v.stalk_mono le_sup_left (hD T f v)) (v.stalk_mono le_sup_right (hD T' f v))
    simpa [Set.indicator_union_of_disjoint h, add_mul, sub_add_sub_comm] using
      sub_mem (v.stalk_mono le_sup_left (hD (T ∪ T') f v)) (v.stalk_mono le_sup_right this)
  rw [residueOn_apply, trace_bracket_congr this]
  simp only [residueOn_apply, bracket, mul_add, add_mul, add_sub_add_comm, map_add]

theorem residueOn_inv {v : Place k F} {t : F} (ht : v.ord t = 1) : residueOn {v} t t⁻¹ = 1 := by
  have h0 : t ≠ 0 := v.ne_zero_of_ord_ne_zero (by omega)
  have ht₀ : t ∈ v.ring := v.ord_nonneg_iff.1 (by omega)
  have he {f} (hf : f ∈ v.ring) : polarPart {v} f = 0 := polarPart_eq_zero (by simpa)
  obtain ⟨φ, hφ, h1⟩ := LinearMap.exists_extend_of_notMem (0 : Dual k (v.stalk (-1)))
    (v := 1) (by rw [mem_stalk, map_one]; decide) 1
  replace hφ {f} (hf : f ∈ v.stalk (-1)) : φ f = 0 := LinearMap.congr_fun hφ ⟨f, hf⟩
  rw [residueOn_apply]
  set a := bracket t (polarPart {v}) * lmul k F t⁻¹
  have ha f : a f ∈ v.stalk 0 := mem_stalk_zero.2 (bracket_mem (Set.mem_singleton v) ht₀ _)
  have key {f} (hf : f ∈ v.stalk 0) : (a - φ.smulRight (a 1)) f = 0 := by
    obtain ⟨c, hc⟩ := exists_sub_smul_mem_stalk (f := 1) (n := -1) (by simp) hf
    have h := mem_stalk_zero.1 (mul_mem_stalk (mem_stalk_of_le (f := t⁻¹) (n := 1) (by simp [ht])) hc)
    have : a (f - c • 1) = 0 :=
      show t * polarPart {v} (t⁻¹ * _) - polarPart {v} (t * (t⁻¹ * _)) = 0 by
        rw [he h, he (mul_mem ht₀ h), mul_zero, sub_zero]
    have hc := hφ hc
    rw [map_sub, sub_eq_zero] at this hc
    simp [this, hc, h1]
  have hfin : (a - φ.smulRight (a 1)).HasFiniteRange :=
    ((hasFiniteRange_bracket _ t).comp_right _).sub
      (hasFiniteRange_of_mem (k ∙ a 1) fun f => Submodule.mem_span_singleton.2 ⟨_, rfl⟩)
  have := finiteRankTrace_eq_zero hfin fun f => key (sub_mem (ha f) (Submodule.smul_mem _ _ (ha 1)))
  rw [map_sub, sub_eq_zero, finiteRankTrace_smulRight] at this
  rw [this, ← h1, ← sub_eq_zero, ← map_sub]
  refine hφ ?_
  simpa [a, h0, he (one_mem _), mul_sub] using mul_mem_stalk (mem_stalk_of_le (neg_le_neg ht.ge))
    (mem_stalk_zero.2 (mem_regularOn.1 (polarPart_sub_mem {v} t⁻¹) v rfl))

end MainClauses.AnabelianReciprocity.Forms.Rigidity.Tate
