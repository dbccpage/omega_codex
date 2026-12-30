import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Residues

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.RiemannSurface
open Rigidity Filter WithZero

variable {k F E : Type*} [Field k] [Field F] [Algebra k F] [IsFunctionField k F]
  [Field E] [Algebra k E] [IsFunctionField k E] {v : Place k F} {f h t : F} {c : k}

def uniformizer (v : Place k F) : F := v.exists_ord_eq_one.choose

theorem ord_uniformizer (v : Place k F) : v.ord (uniformizer v) = 1 := v.exists_ord_eq_one.choose_spec

theorem uniformizer_mem (v : Place k F) : uniformizer v ∈ v.ring :=
  v.ord_nonneg_iff.1 (by simp [ord_uniformizer])

theorem transcendental_uniformizer (v : Place k F) : Transcendental k (uniformizer v) :=
  v.transcendental_of_ord_ne_zero (by simp [ord_uniformizer])

variable (k) in
theorem eventually_cofinite_mem (f : F) : ∀ᶠ v : Place k F in cofinite, f ∈ v.ring :=
  (eventually_cofinite.2 (Place.finite_ord_ne_zero k f)).mono fun v h => v.ord_nonneg_iff.1 h.ge

theorem valuation_lt_one_iff : v.valuation f < 1 ↔ f = 0 ∨ 0 < v.ord f := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  rw [v.valuation_eq_exp hf, ← exp_zero, exp_lt_exp]
  simp [hf]

theorem valuation_le_exp_neg_one (hf : v.valuation f < 1) : v.valuation f ≤ exp (-1) := by
  obtain rfl | h := valuation_lt_one_iff.1 hf
  · simp
  rw [v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero h.ne'), exp_le_exp]
  omega

omit [IsFunctionField k F] in
theorem sub_algebraMap_ne_zero (ht : Transcendental k t) (c : k) : t - algebraMap k F c ≠ 0 :=
  fun h => ht (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)

variable [IsAlgClosed k]

theorem eval_of_notMem (hf : f ∉ v.ring) : v.eval f = 0 := by simp [Place.eval, hf]

theorem valuation_sub_eval_lt (hf : f ∈ v.ring) : v.valuation (f - algebraMap k F (v.eval f)) < 1 :=
  (v.eval_eq_iff hf).1 rfl

theorem valuation_sub_lt_iff : v.valuation (f - algebraMap k F c) < 1 ↔ f ∈ v.ring ∧ v.eval f = c := by
  refine ⟨fun h => ?_, fun h => (v.eval_eq_iff h.1).1 h.2⟩
  have : f ∈ v.ring := by simpa using add_mem (v.valuation_le_one_iff.1 h.le) (v.algebraMap_mem c)
  exact ⟨this, (v.eval_eq_iff this).2 h⟩

theorem mem_and_eval_of_ord_pos (h : 0 < v.ord (f - algebraMap k F c)) : f ∈ v.ring ∧ v.eval f = c :=
  valuation_sub_lt_iff.1 (valuation_lt_one_iff.2 (.inr h))

theorem ord_sub_pos_iff (ht : Transcendental k t) :
    0 < v.ord (t - algebraMap k F c) ↔ t ∈ v.ring ∧ v.eval t = c := by
  rw [← valuation_sub_lt_iff, valuation_lt_one_iff, or_iff_right (sub_algebraMap_ne_zero ht c)]

@[simp] theorem eval_algebraMap (v : Place k F) (c : k) : v.eval (algebraMap k F c) = c :=
  (v.eval_eq_iff (v.algebraMap_mem c)).2 (by simp)

@[simp] theorem eval_zero (v : Place k F) : v.eval 0 = 0 := by simpa using eval_algebraMap v 0

@[simp] theorem eval_one (v : Place k F) : v.eval 1 = 1 := by simpa using eval_algebraMap v 1

theorem eval_add (hf : f ∈ v.ring) (hh : h ∈ v.ring) : v.eval (f + h) = v.eval f + v.eval h := by
  rw [v.eval_eq_iff (add_mem hf hh), map_add, add_sub_add_comm]
  exact v.valuation.map_add_lt (valuation_sub_eval_lt hf) (valuation_sub_eval_lt hh)

theorem eval_sub (hf : f ∈ v.ring) (hh : h ∈ v.ring) : v.eval (f - h) = v.eval f - v.eval h := by
  rw [eq_sub_iff_add_eq, ← eval_add (sub_mem hf hh) hh, sub_add_cancel]

theorem eval_mul (hf : f ∈ v.ring) (hh : h ∈ v.ring) : v.eval (f * h) = v.eval f * v.eval h := by
  have key {a b : F} (ha : a ∈ v.ring) (hb : v.valuation b < 1) : v.valuation (a * b) < 1 := by
    rw [map_mul]
    exact mul_lt_of_le_one_of_lt (v.valuation_le_one_iff.2 ha) hb
  rw [v.eval_eq_iff (mul_mem hf hh), map_mul]
  convert v.valuation.map_add_lt (key hh (valuation_sub_eval_lt hf))
    (key (v.algebraMap_mem (v.eval f)) (valuation_sub_eval_lt hh)) using 2
  ring

theorem eval_ne_zero_iff_valuation : v.eval f ≠ 0 ↔ v.valuation f = 1 := by
  by_cases hf : f ∈ v.ring
  · simp [v.eval_eq_iff hf, (v.valuation_le_one_iff.2 hf).lt_iff_ne]
  · simpa [eval_of_notMem hf] using fun h : v.valuation f = 1 => hf (v.valuation_le_one_iff.1 h.le)

theorem eval_ne_zero_iff : v.eval f ≠ 0 ↔ f ≠ 0 ∧ v.ord f = 0 := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  rw [eval_ne_zero_iff_valuation, v.valuation_eq_exp hf]
  simp [hf]

theorem eval_eq_zero_of_ord_ne_zero (hf : v.ord f ≠ 0) : v.eval f = 0 :=
  not_not.1 fun h => hf (eval_ne_zero_iff.1 h).2

@[simp] theorem eval_uniformizer (v : Place k F) : v.eval (uniformizer v) = 0 :=
  eval_eq_zero_of_ord_ne_zero (by simp [ord_uniformizer])

theorem mem_of_eval_ne_zero (hf : v.eval f ≠ 0) : f ∈ v.ring := not_not.1 (mt eval_of_notMem hf)

theorem eval_inv (v : Place k F) (f : F) : v.eval f⁻¹ = (v.eval f)⁻¹ := by
  have : v.eval f⁻¹ ≠ 0 ↔ v.eval f ≠ 0 := by simp only [eval_ne_zero_iff]; simp
  by_cases hf : v.eval f = 0
  · simpa [hf] using this
  apply eq_inv_of_mul_eq_one_left
  rw [← eval_mul (mem_of_eval_ne_zero (this.2 hf)) (mem_of_eval_ne_zero hf),
    inv_mul_cancel₀ (eval_ne_zero_iff.1 hf).1, eval_one]

theorem eval_mul_of_ne_zero (hh : v.eval h ≠ 0) (f : F) : v.eval (f * h) = v.eval f * v.eval h := by
  by_cases hf : f ∈ v.ring
  · exact eval_mul hf (mem_of_eval_ne_zero hh)
  rw [eval_of_notMem hf, zero_mul, eval_of_notMem]
  rwa [← v.valuation_le_one_iff, map_mul, eval_ne_zero_iff_valuation.1 hh, mul_one, v.valuation_le_one_iff]

theorem eval_smul (v : Place k F) (c : k) (f : F) : v.eval (c • f) = c * v.eval f := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  rw [Algebra.smul_def, mul_comm, eval_mul_of_ne_zero (by simpa), eval_algebraMap, mul_comm]

theorem eval_zpow (hf : v.eval f ≠ 0) (n : ℤ) : v.eval (f ^ n) = v.eval f ^ n := by
  have (m : ℕ) : v.eval (f ^ m) = v.eval f ^ m := by
    induction m <;> simp [pow_succ, eval_mul_of_ne_zero hf, *]
  cases n <;> simp [eval_inv, this]

theorem eval_comap (φ : F →ₐ[k] E) (w : Place k E) (f : F) : (w.comap φ).eval f = w.eval (φ f) := by
  by_cases hf : φ f ∈ w.ring
  · rw [(w.comap φ).eval_eq_iff hf, valuation_lt_one_iff, Place.ord_comap_pos_iff, ← map_eq_zero φ,
      ← valuation_lt_one_iff, map_sub, φ.commutes]
    exact valuation_sub_eval_lt hf
  · rw [eval_of_notMem hf, eval_of_notMem (v := w.comap φ) hf]

variable (k) in
theorem eventually_eval_ne_zero (hf : f ≠ 0) : ∀ᶠ v : Place k F in cofinite, v.eval f ≠ 0 :=
  (eventually_cofinite.2 (Place.finite_ord_ne_zero k f)).mono fun _ h => eval_ne_zero_iff.2 ⟨hf, h⟩

variable (k) in
theorem eventually_eval_add (f h : F) :
    ∀ᶠ v : Place k F in cofinite, v.eval (f + h) = v.eval f + v.eval h := by
  filter_upwards [eventually_cofinite_mem k f, eventually_cofinite_mem k h] with v using eval_add

variable (k) in
theorem eventually_eval_mul (f h : F) :
    ∀ᶠ v : Place k F in cofinite, v.eval (f * h) = v.eval f * v.eval h := by
  filter_upwards [eventually_cofinite_mem k f, eventually_cofinite_mem k h] with v using eval_mul

theorem eq_of_frequently_eval_eq (H : ∃ᶠ v : Place k F in cofinite, v.eval f = v.eval h) : f = h := by
  by_contra hne
  apply H
  filter_upwards [eventually_cofinite_mem k f, eventually_cofinite_mem k h,
    eventually_eval_ne_zero k (sub_ne_zero.2 hne)] with v hf hh hv
  rwa [eval_sub hf hh, sub_ne_zero] at hv

theorem exists_forall_eval_eq (s : Finset (Place k F)) (a : Place k F → k) :
    ∃ f : F, ∀ v ∈ s, f ∈ v.ring ∧ v.eval f = a v := by
  obtain ⟨f, hf⟩ := Place.exists_approximation s (fun v => algebraMap k F (a v)) fun _ => -1
  exact ⟨f, fun v hv => valuation_sub_lt_iff.1 ((hf v hv).trans_lt (by decide))⟩

variable [CharZero k]

omit [IsAlgClosed k] [CharZero k] [IsFunctionField k F] in
theorem derivative_sub_algebraMap (t : F) (c : k) :
    derivative k (t - algebraMap k F c) = derivative k t := by
  unfold derivative
  congr! 3 <;> simp

theorem exists_eq_eval_add_mul (ht : v.ord t = 1) (hf : f ∈ v.ring) :
    ∃ h ∈ v.ring, f - algebraMap k F (v.eval f) = t * h ∧ v.eval (derivative k t f) = v.eval h := by
  have h₁ : v.ord t ≠ 0 := by omega
  have h₀ := v.ne_zero_of_ord_ne_zero h₁
  have tm : t ∈ v.ring := v.ord_nonneg_iff.1 (by omega)
  obtain ⟨h, hh, e⟩ : ∃ h ∈ v.ring, f - algebraMap k F (v.eval f) = t * h := by
    refine ⟨_, ?_, (mul_div_cancel₀ _ h₀).symm⟩
    rw [← v.valuation_le_one_iff, map_div₀, v.valuation_eq_exp h₀, ht, div_le_one₀ exp_pos]
    exact valuation_le_exp_neg_one (valuation_sub_eval_lt hf)
  have : derivative k t f = t * derivative k t h + h := by
    simpa [derivative_self (v.transcendental_of_ord_ne_zero h₁)] using congrArg (derivative k t) e
  refine ⟨h, hh, e, ?_⟩
  rw [this, eval_add (mul_mem tm (v.derivative_mem ht hh)) hh, eval_mul tm (v.derivative_mem ht hh),
    eval_eq_zero_of_ord_ne_zero h₁, zero_mul, zero_add]

theorem residue_div_sub (ht : v.ord (t - algebraMap k F c) ≠ 0) (hf : f ∈ v.ring) :
    v.residue t (f / (t - algebraMap k F c)) = v.ord (t - algebraMap k F c) * v.eval f := by
  have tr := v.transcendental_of_ord_ne_zero ht
  have h₁ : v.residue t (t - algebraMap k F c)⁻¹ = v.ord (t - algebraMap k F c) := by
    have : derivative k (t - algebraMap k F c) t = 1 := by simpa using derivative_self tr
    rw [v.residue_eq tr, this, mul_one, v.residue_inv]
  have h₂ : v.residue t ((f - algebraMap k F (v.eval f)) / (t - algebraMap k F c)) = 0 := by
    apply v.residue_eq_zero
    rw [canonicalDivisor_apply_of_ord_ne_zero c ht, map_div₀,
      v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero ht), div_le_iff₀ exp_pos, ← exp_add]
    exact (valuation_le_exp_neg_one (valuation_sub_eval_lt hf)).trans (exp_le_exp.2 (by omega))
  rwa [sub_div, map_sub, sub_eq_zero, div_eq_mul_inv (algebraMap k F _), ← Algebra.smul_def, map_smul, h₁,
    smul_eq_mul, mul_comm] at h₂

end MainClauses.AnabelianReciprocity.Forms.Prym.RiemannSurface
