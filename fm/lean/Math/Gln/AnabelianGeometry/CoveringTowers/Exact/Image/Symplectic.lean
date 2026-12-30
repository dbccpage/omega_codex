import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Matrix

variable {l F : Type} [Fintype l] [DecidableEq l] [Field F]

abbrev symplecticAdjoint (x : Matrix (l ⊕ l) (l ⊕ l) F) : Matrix (l ⊕ l) (l ⊕ l) F := -(J l F * xᵀ * J l F)

namespace SymplecticAdjoint

open Symplectic hiding transvection

variable {x y : Matrix (l ⊕ l) (l ⊕ l) F} {u v : l ⊕ l → F} {W : Submodule F (Matrix (l ⊕ l) (l ⊕ l) F)}

theorem ext_form (h : ∀ u v, form u (x *ᵥ v) = form u (y *ᵥ v)) : x = y := by
  ext i j
  obtain ⟨u, hu⟩ := exists_form_eq_dotProduct (Pi.single i (1 : F))
  simpa [hu] using h u (Pi.single j 1)

theorem form_adjoint (x : Matrix (l ⊕ l) (l ⊕ l) F) (u v) :
    form u (symplecticAdjoint x *ᵥ v) = -form v (x *ᵥ u) := by
  rw [form_swap, ← form_coordinates x]
  rfl

theorem form_sub_right (u v w : l ⊕ l → F) : form u (v - w) = form u v - form u w := by
  simp [form, mulVec_sub]

theorem adjoint_add_adjoint (x : Matrix (l ⊕ l) (l ⊕ l) F) :
    symplecticAdjoint (x + symplecticAdjoint x) = x + symplecticAdjoint x :=
  ext_form fun u v => by simp only [form_adjoint, add_mulVec, form_add_right]; ring

theorem adjoint_sub_adjoint (x : Matrix (l ⊕ l) (l ⊕ l) F) :
    symplecticAdjoint (x - symplecticAdjoint x) = -(x - symplecticAdjoint x) :=
  ext_form fun u v => by simp only [form_adjoint, neg_sub, sub_mulVec, form_sub_right]; ring

theorem trace_adjoint_mul (x y : Matrix (l ⊕ l) (l ⊕ l) F) :
    (symplecticAdjoint x * y).trace = (x * symplecticAdjoint y).trace := by
  rw [← trace_transpose (_ * y)]
  simp only [transpose_mul, transpose_neg, J_transpose, transpose_transpose, neg_mul, mul_neg, neg_neg,
    trace_neg]
  rw [← mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

theorem trace_add_adjoint (h : x.trace = 0) : (x + symplecticAdjoint x).trace = 0 := by
  simp [trace_mul_cycle (J l F) xᵀ, J_squared, h]

theorem trace_mul_rankOne (y : Matrix (l ⊕ l) (l ⊕ l) F) (u v) :
    (y * rankOne u v).trace = form v (y *ᵥ u) := by
  rw [rankOne, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, form]

theorem adjoint_eq_self (h : ∀ v, form v (x *ᵥ v) = 0) : symplecticAdjoint x = x :=
  ext_form fun u v => by
    have := h (u + v)
    simp only [mulVec_add, form_add_left, form_add_right, h] at this
    rw [form_adjoint]
    linear_combination -this

theorem form_eq_neg (h : symplecticAdjoint x = x) (u v) : form v (x *ᵥ u) = -form u (x *ᵥ v) := by
  rw [← form_adjoint, h]

theorem mem_of_trace (h : ∀ y, (∀ w ∈ W, (y * w).trace = 0) → (y * x).trace = 0) : x ∈ W := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W x).1 fun f hf => ?_
  have key (w) : (Matrix.of (fun i j => f (single j i 1)) * w).trace = f w := by
    induction w using Matrix.induction_on' with
    | h_zero => simp
    | h_add a b ha hb => rw [mul_add, trace_add, map_add, ha, hb]
    | h_std_basis i j c =>
      rw [trace_mul_single, op_smul_eq_smul, of_apply, ← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [← key]
  exact h _ fun w hw => (key w).trans ((W.mem_dualAnnihilator f).1 hf w hw)

def conj (v : l ⊕ l → F) (a : F) (x : Matrix (l ⊕ l) (l ⊕ l) F) : Matrix (l ⊕ l) (l ⊕ l) F :=
  Symplectic.transvection v a * x * Symplectic.transvection v (-a)

theorem transvection_neg_mulVec (w v : l ⊕ l → F) (a : F) :
    Symplectic.transvection w a *ᵥ Symplectic.transvection w (-a) *ᵥ v = v := by
  rw [mulVec_mulVec, Symplectic.transvection_mul]
  simp [transvection_eq]

theorem form_conj (w u v : l ⊕ l → F) (a : F) : form u (conj w (-a) x *ᵥ v) =
    form (Symplectic.transvection w a *ᵥ u) (x *ᵥ Symplectic.transvection w a *ᵥ v) := by
  rw [← form_mulVec (transvection_mem w a), conj, ← mulVec_mulVec, ← mulVec_mulVec,
    transvection_neg_mulVec, neg_neg]

def bracket (u v : l ⊕ l → F) (x : Matrix (l ⊕ l) (l ⊕ l) F) : Matrix (l ⊕ l) (l ⊕ l) F :=
  form u (x *ᵥ v) • rankOne u v + form v (x *ᵥ u) • rankOne v u

theorem smul_bracket (h : form u v = 0) (x) : (2 * 2 : F) • bracket u v x =
    conj u 1 (conj v (-1) x - conj v 1 x) - conj u (-1) (conj v (-1) x - conj v 1 x) := by
  have hc (v : l ⊕ l → F) (x) :
      conj v 1 x - conj v (-1) x = (2 : F) • (rankOne v v * x - x * rankOne v v) := by
    simp only [conj, transvection_eq, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  rw [hc, ← neg_sub (conj v 1 x), hc, ← neg_smul]
  refine ext_iff_mulVec.2 fun z => ?_
  simp only [bracket, ← mulVec_mulVec, smul_mulVec, add_mulVec, sub_mulVec, rankOne_mulVec, mulVec_smul,
    mulVec_sub, form_swap u v, h]
  module

theorem bracket_self : bracket v v x = (2 * form v (x *ᵥ v)) • rankOne v v := by
  rw [bracket, two_mul, add_smul]

theorem bracket_of_eq (h : symplecticAdjoint x = x) :
    bracket u v x = form u (x *ᵥ v) • (rankOne u v - rankOne v u) := by
  rw [bracket, form_eq_neg h u v]
  module

theorem exists_form_ne_zero (hl : (Fintype.card (l ⊕ l) : F) ≠ 0) (h : x.trace = 0) (hx : x ≠ 0) :
    ∃ u v, form u v = 0 ∧ form u (x *ᵥ v) ≠ 0 := by
  contrapose! hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (mem_bot_of_form_mulVec hx)
  rw [Algebra.algebraMap_eq_smul_one, trace_smul, trace_one, smul_eq_zero_iff_left hl] at h
  simp [h]

variable (h2 : (2 : F) ≠ 0)
include h2

section Stable

variable (hW : ∀ v a, ∀ x ∈ W, conj v a x ∈ W)
include hW

theorem bracket_mem (h : form u v = 0) (hx : x ∈ W) : bracket u v x ∈ W := by
  have := sub_mem (hW v (-1) x hx) (hW v 1 x hx)
  rw [← W.smul_mem_iff (mul_ne_zero h2 h2), smul_bracket h]
  exact sub_mem (hW _ _ _ this) (hW _ _ _ this)

theorem rankOne_mem (hx : x ∈ W) (h : form v (x *ᵥ v) ≠ 0) : rankOne v v ∈ W := by
  rw [← W.smul_mem_iff (mul_ne_zero h2 h), ← bracket_self]
  exact bracket_mem h2 hW (form_self v) hx

theorem mem_of_skew (hv : v ≠ 0) (h : rankOne v v ∈ W) (hx : symplecticAdjoint x = -x) : x ∈ W := by
  refine mem_of_trace fun y hy => ?_
  have hself : symplecticAdjoint y = y := adjoint_eq_self fun w => by
    obtain rfl | hw := eq_or_ne w 0
    · simp [form]
    obtain ⟨u, huv, huw⟩ := exists_isUnit_form (exists_isUnit_of_ne_zero hv) (exists_isUnit_of_ne_zero hw)
    rw [← trace_mul_rankOne]
    refine hy _ (rankOne_mem h2 hW (rankOne_mem (v := u) h2 hW h ?_) ?_) <;>
      rw [rankOne_mulVec, form_smul_right]
    · simpa [form_swap u v] using huv
    · simpa [form_swap u w] using huw
  have := trace_adjoint_mul y x
  rw [hself, hx, mul_neg, trace_neg] at this
  exact mul_left_cancel₀ h2 (by linear_combination this)

theorem mem_of_selfAdjoint (hl : (Fintype.card (l ⊕ l) : F) ≠ 0) (hy : y ∈ W) (hy₁ : y.trace = 0)
    (hy₂ : symplecticAdjoint y = y) (hy₀ : y ≠ 0) (hx₁ : x.trace = 0) (hx₂ : symplecticAdjoint x = x) :
    x ∈ W := by
  let P (v) := ∃ z ∈ W, symplecticAdjoint z = z ∧ ∃ u, form u v = 0 ∧ form u (z *ᵥ v) ≠ 0
  have step {v w} (h : IsUnit (form w v)) : P w → P v := by
    rintro ⟨z, hz, hself, u, hu, hne⟩
    obtain ⟨a, ha⟩ := exists_transvection_mulVec_eq h
    refine ⟨_, hW (w - v) (-a) z hz, ext_form fun _ _ => ?_, Symplectic.transvection (w - v) (-a) *ᵥ u, ?_, ?_⟩
    · rw [form_adjoint, form_conj, form_conj, ← form_eq_neg hself]
    · rwa [← form_mulVec (transvection_mem (w - v) a), transvection_neg_mulVec, ha]
    · rwa [form_conj, transvection_neg_mulVec, ha]
  have wedge {u v} (huv : form u v = 0) : rankOne u v - rankOne v u ∈ W := by
    obtain rfl | hv := eq_or_ne v 0
    · simp [rankOne]
    obtain ⟨u₀, v₀, h₀⟩ := exists_form_ne_zero hl hy₁ hy₀
    obtain ⟨w, hwv, hw₀⟩ := exists_isUnit_form (w := v₀) (exists_isUnit_of_ne_zero hv)
      (exists_isUnit_of_ne_zero (by rintro rfl; simp [form] at h₀))
    obtain ⟨z, hz, hself, t, ht, hne⟩ := step hwv (step (form_swap w v₀ ▸ hw₀.neg) ⟨y, hy, hy₂, u₀, h₀⟩)
    have key {u} (h : form u v = 0) (hne : form u (z *ᵥ v) ≠ 0) : rankOne u v - rankOne v u ∈ W := by
      rw [← W.smul_mem_iff hne, ← bracket_of_eq hself]
      exact bracket_mem h2 hW h hz
    obtain h | h := ne_or_eq (form u (z *ᵥ v)) 0
    · exact key huv h
    convert sub_mem (key (u := u + t) (by simp [form_add_left, huv, ht]) (by simpa [form_add_left, h]))
      (key ht hne) using 1
    simp only [rankOne, add_vecMul, vecMulVec_add, add_vecMulVec]
    abel
  refine mem_of_trace fun z hz => ?_
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (mem_bot_of_form_mulVec (X := z + symplecticAdjoint z) fun u v h => by
    have := hz _ (wedge h)
    rw [mul_sub, trace_sub, trace_mul_rankOne, trace_mul_rankOne] at this
    rw [add_mulVec, form_add_right, form_adjoint]
    linear_combination -this)
  have := congrArg (fun z => (z * x).trace) hc
  simp only [← Algebra.smul_def, trace_smul, hx₁, smul_zero, add_mul, trace_add, trace_adjoint_mul, hx₂]
    at this
  exact mul_left_cancel₀ h2 (by linear_combination -this)

end Stable

variable {θ : Module.End F (Matrix (l ⊕ l) (l ⊕ l) F)} (hθ : ∀ v a x, θ (conj v a x) = conj v a (θ x))
include hθ

theorem map_bracket (h : form u v = 0) (x) : θ (bracket u v x) = bracket u v (θ x) :=
  smul_right_injective _ (mul_ne_zero h2 h2) (by simp only [← map_smul, smul_bracket h, map_sub, hθ])

omit h2 in
theorem conj_mem_eigenspace (c : F) (v a x) (h : x ∈ θ.eigenspace c) : conj v a x ∈ θ.eigenspace c := by
  rw [Module.End.mem_eigenspace_iff] at h ⊢
  rw [hθ, h]
  simp [conj]

omit [Fintype l] [DecidableEq l] h2 hθ in
theorem mem_eigenspace {a b : F} (ha : a ≠ 0) (h : θ (a • x) = b • x) : x ∈ θ.eigenspace (a⁻¹ * b) := by
  rw [Module.End.mem_eigenspace_iff, mul_smul, ← h, map_smul, inv_smul_smul₀ ha]

theorem exists_smul_of_skew : ∃ c : F, ∀ x, symplecticAdjoint x = -x → θ x = c • x := by
  obtain _ | _ := isEmpty_or_nonempty (l ⊕ l)
  · exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : l ⊕ l → F)
  obtain ⟨u, hu⟩ := exists_form_eq_one (exists_isUnit_of_ne_zero hv)
  have h := map_bracket h2 hθ (form_self v) (rankOne u u)
  rw [bracket_self, bracket_self] at h
  exact ⟨_, fun x hx => Module.End.mem_eigenspace_iff.1 (mem_of_skew h2 (conj_mem_eigenspace hθ _) hv
    (mem_eigenspace (by simpa [rankOne_mulVec, hu, form_swap u v]) h) hx)⟩

theorem exists_smul_of_selfAdjoint (hl : (Fintype.card (l ⊕ l) : F) ≠ 0) :
    ∃ c : F, ∀ x, x.trace = 0 → symplecticAdjoint x = x → θ x = c • x := by
  by_cases! h : ∀ y : Matrix (l ⊕ l) (l ⊕ l) F, y.trace = 0 → symplecticAdjoint y = y → y = 0
  · exact ⟨0, fun x h₁ h₂ => by simp [h x h₁ h₂]⟩
  obtain ⟨y, hy₁, hy₂, hy₀⟩ := h
  obtain ⟨u, v, huv, hne⟩ := exists_form_ne_zero hl hy₁ hy₀
  have hself : symplecticAdjoint (θ y) = θ y := adjoint_eq_self fun w => by
    have h := map_bracket h2 hθ (form_self w) y
    rw [bracket_of_eq hy₂, bracket_self] at h
    simpa [trace_mul_rankOne, h2] using congrArg (fun z => (θ y * z).trace) h
  have h := map_bracket h2 hθ huv y
  rw [bracket_of_eq hy₂, bracket_of_eq hself] at h
  refine ⟨_, fun x h₁ h₂ => Module.End.mem_eigenspace_iff.1 (mem_of_selfAdjoint h2
    (conj_mem_eigenspace hθ _) hl (mem_eigenspace hne h) ?_ (ext_form fun a b => ?_) (fun h => ?_) h₁ h₂)⟩
  · rw [← one_mul (_ - _), mul_sub, trace_sub, trace_mul_rankOne, trace_mul_rankOne]
    simp [form_swap u v, huv]
  · simp only [form_adjoint, sub_mulVec, rankOne_mulVec, form_sub_right, form_smul_right, form_swap u a,
      form_swap u b, form_swap v a, form_swap v b]
    ring
  · have := trace_mul_rankOne y u v
    rw [sub_eq_zero.1 h, trace_mul_rankOne, form_eq_neg hy₂ u v] at this
    exact mul_ne_zero h2 hne (by linear_combination this)

end SymplecticAdjoint

open SymplecticAdjoint

omit [DecidableEq l] in
private theorem two_ne_zero_of_card (hl : (Fintype.card (l ⊕ l) : F) ≠ 0) : (2 : F) ≠ 0 := by
  rw [Fintype.card_sum, Nat.cast_add, ← two_mul] at hl
  exact left_ne_zero_of_mul hl

theorem stable_cases (hl : (Fintype.card (l ⊕ l) : F) ≠ 0) {W : Submodule F (Matrix (l ⊕ l) (l ⊕ l) F)}
    (h0 : ∀ x ∈ W, x.trace = 0)
    (hW : ∀ v a, ∀ x ∈ W, Symplectic.transvection v a * x * Symplectic.transvection v (-a) ∈ W) :
    W = ⊥ ∨ (∀ x, x ∈ W ↔ symplecticAdjoint x = -x) ∨
      (∀ x, x ∈ W ↔ x.trace = 0 ∧ symplecticAdjoint x = x) ∨ ∀ x, x ∈ W ↔ x.trace = 0 := by
  have h2 := two_ne_zero_of_card hl
  refine or_iff_not_imp_left.2 fun hne => ?_
  by_cases! h : ∀ x ∈ W, ∀ v, Symplectic.form v (x *ᵥ v) = 0
  · obtain ⟨y, hy, hy₀⟩ := W.ne_bot_iff.1 hne
    exact .inr (.inl fun x => ⟨fun hx => ⟨h0 x hx, adjoint_eq_self (h x hx)⟩,
      fun hx => mem_of_selfAdjoint h2 hW hl hy (h0 y hy) (adjoint_eq_self (h y hy)) hy₀ hx.1 hx.2⟩)
  obtain ⟨z, hz, v, hv⟩ := h
  have hskew {x} : symplecticAdjoint x = -x → x ∈ W :=
    mem_of_skew h2 hW (by rintro rfl; simp [Symplectic.form] at hv) (rankOne_mem h2 hW hz hv)
  by_cases! h : ∀ x ∈ W, symplecticAdjoint x = -x
  · exact .inl fun x => ⟨h x, hskew⟩
  obtain ⟨y, hy, hy₀⟩ := h
  have key (x) : x + symplecticAdjoint x ∈ W ↔ x ∈ W := by
    rw [← W.add_mem_iff_left (hskew (adjoint_sub_adjoint x)), add_add_sub_cancel, ← two_smul F,
      W.smul_mem_iff h2]
  exact .inr (.inr fun x => ⟨h0 x, fun hx => (key x).1 (mem_of_selfAdjoint h2 hW hl ((key y).2 hy)
    (trace_add_adjoint (h0 y hy)) (adjoint_add_adjoint y) (mt eq_neg_of_add_eq_zero_right hy₀)
    (trace_add_adjoint hx) (adjoint_add_adjoint x))⟩)

theorem exists_eq_of_equivariant (hl : (Fintype.card (l ⊕ l) : F) ≠ 0)
    (θ : Module.End F (Matrix (l ⊕ l) (l ⊕ l) F))
    (hθ : ∀ v a x, θ (Symplectic.transvection v a * x * Symplectic.transvection v (-a)) =
      Symplectic.transvection v a * θ x * Symplectic.transvection v (-a)) :
    ∃ a b : F, ∀ x, x.trace = 0 → θ x = a • x + b • symplecticAdjoint x := by
  have h2 := two_ne_zero_of_card hl
  obtain ⟨a, ha⟩ := exists_smul_of_skew h2 hθ
  obtain ⟨b, hb⟩ := exists_smul_of_selfAdjoint h2 hθ hl
  refine ⟨2⁻¹ * (b + a), 2⁻¹ * (b - a), fun x hx => ?_⟩
  have h₁ := ha _ (adjoint_sub_adjoint x)
  have h₂ := hb _ (trace_add_adjoint hx) (adjoint_add_adjoint x)
  rw [map_sub] at h₁
  rw [map_add] at h₂
  rw [mul_smul, mul_smul, ← smul_add, eq_inv_smul_iff₀ h2]
  linear_combination (norm := module) h₁ + h₂

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
