import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.HadamardLemma

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset
open scoped ContDiff

variable {n : ℕ} (t u : ℝ) (x : Point n) (e : Bool) {j k : ℤ} {A B : FormOperator n}

def isA : Idx n → ℕ := Sum.elim (Sum.elim 0 1) (Sum.elim 0 1)

@[simp] theorem isA_idx (a : Period n) : isA (idx e a) = Sum.elim (γ := ℕ) 0 1 a := by cases e <;> rfl

def zoom : Point n →L[ℂ] Point n :=
  (ContinuousLinearMap.id ℂ _).prodMap ((ContinuousLinearMap.id ℂ _).prodMap ((t : ℂ) • .id ℂ _))

theorem zoom_apply : zoom t x = (x.1, x.2.1, (t : ℂ) • x.2.2) := rfl
@[simp] theorem zoom_g : (zoom t x).1 = x.1 := rfl
@[simp] theorem zoom_p : (zoom t x).2.1 = x.2.1 := rfl
@[simp] theorem zoom_α (k) : (zoom t x).2.2 k = t * x.2.2 k := rfl
@[simp] theorem zoom_mem : zoom t x ∈ dom n ↔ x ∈ dom n := .rfl
@[simp] theorem detAt_zoom : detAt (zoom t x) = detAt x := rfl
@[simp] theorem dualP_zoom (i) : dualP i (zoom t x) = dualP i x := by simp [dualP_apply]
@[simp] theorem βC_zoom (i) : βC i (zoom t x) = t * βC i x := by simp [βC, mul_sum, mul_assoc]
@[simp] theorem yAt_zoom : yAt (zoom t x) = t * yAt x := by simp [yAt_eq, mul_sum, mul_assoc]

def stretch : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) := .pi fun s => (t : ℂ) ^ (∑ a ∈ s, isA a) • .proj s

theorem stretch_apply (w : ExteriorFockSpace (Idx n)) (s) : stretch t w s = (t : ℂ) ^ (∑ a ∈ s, isA a) * w s := rfl

def dil : FormOperator n := .of (fun W x => stretch t (W (zoom t x)))
  (fun W x hx => ((cliff (stretch t) W).smooth (zoom t x) hx).comp x ((zoom t).restrictScalars ℝ).contDiff.contDiffAt)
  (by simp) (by simp)

theorem dil_apply (W : Forms n) : dil t W x = stretch t (W (zoom t x)) := by
  by_cases h : x ∈ dom n
  · exact FormOperator.of_apply h
  · rw [Forms.apply_of_notMem _ h, Forms.apply_of_notMem W (x := zoom t x) h, map_zero]

theorem dil_dil (W : Forms n) : dil t (dil u W) = dil (t * u) W := Forms.ext fun x _ => by
  have : zoom u (zoom t x) = zoom (t * u) x := by ext <;> simp; ring
  ext s; simp [dil_apply, stretch_apply, this, mul_pow, mul_assoc]

@[simp] theorem dil_one (W : Forms n) : dil 1 W = W := Forms.ext fun x _ => by
  ext s; simp [dil_apply, stretch_apply, zoom_apply]

def homog (n : ℕ) (k : ℤ) : Submodule ℂ (FormOperator n) where
  carrier := {B | ∀ t : ℝ, t ≠ 0 → ∀ W, dil t (B W) = (t : ℂ) ^ k • B (dil t W)}
  zero_mem' _ _ _ := by simp
  add_mem' a b t h W := by simp [a t h, b t h]
  smul_mem' c _ a t h W := by simp [a t h, smul_comm c]

theorem homog_mul {l} (a : A ∈ homog n j) (b : B ∈ homog n k) (e : j + k = l := by rfl) : A * B ∈ homog n l := fun t h W => by
  simp [a t h, b t h, ← e, zpow_add₀ (Complex.ofReal_ne_zero.2 h), mul_smul]

def level (n : ℕ) : Subalgebra ℂ (FormOperator n) := (homog n 0).toSubalgebra (fun _ _ _ => by simp) fun _ _ a b => homog_mul a b

variable {t} in
theorem dil_level (b : B ∈ level n) (h : t ≠ 0) (W) : dil t (B W) = B (dil t W) := by simpa using b t h W

theorem mul_homog {h : Coef n} (z : ∀ t : ℝ, t ≠ 0 → ∀ x, h (zoom t x) = (t : ℂ) ^ k * h x) : mul h ∈ homog n k :=
  fun t p W => Forms.ext fun x _ => by simp [dil_apply, z t p, mul_smul]

theorem wedge_homog (a : Idx n) : cliff (wedge a) ∈ homog n (isA a) := fun t _ W => Forms.ext fun x _ => by
  ext s
  by_cases m : a ∈ s <;> simp [dil_apply, stretch_apply, ExteriorFockSpace.wedge_apply, m]
  rw [← add_sum_erase s _ m]; ring

theorem contract_homog (a : Idx n) : cliff (contract a) ∈ homog n (-isA a) := fun t h W => Forms.ext fun x _ => by
  have := Complex.ofReal_ne_zero.2 h
  ext s
  by_cases m : a ∈ s <;> simp [dil_apply, stretch_apply, ExteriorFockSpace.contract_apply, m]
  rw [pow_add]; field_simp

theorem wd_homog {X : SmoothVectorField n} (z : ∀ t : ℝ, t ≠ 0 → ∀ x, X (zoom t x) = (t : ℂ) ^ k • zoom t (X x)) : wd e X ∈ homog n k :=
  fun t p W => Forms.ext fun x hx => by
    have m : zoom t x ∈ dom n := hx
    rw [dil_apply, Forms.smul_apply, wd_apply hx, wd_apply m, z t p, wirtinger_smul_right, map_smul, map_zpow₀, tw_ofReal,
      ← wirtinger_clm_comp _ (W.smooth.diff m)]
    exact congrArg _ (wirtinger_eq_of_eq_on_line ((cliff (stretch t) W).smooth.diff m) ((dil t W).smooth.diff hx) (by simp [dil_apply]) e)

theorem wedgeOp_homog {h : Period n → Coef n}
    (z : ∀ a, ∀ t : ℝ, t ≠ 0 → ∀ x, h a (zoom t x) = (t : ℂ) ^ (k - isA (idx e a)) * h a x) : wedgeOp e h ∈ homog n k :=
  sum_mem fun a _ => homog_mul (mul_homog (k := k - isA (idx e a)) fun t p x => by simp [z a t p]) (wedge_homog _) (by ring)

theorem contractOp_homog {h : Period n → Coef n}
    (z : ∀ a, ∀ t : ℝ, t ≠ 0 → ∀ x, h a (zoom t x) = (t : ℂ) ^ (k + isA (idx e a)) * h a x) : contractOp e h ∈ homog n k :=
  sum_mem fun a _ => homog_mul (mul_homog (k := k + isA (idx e a)) fun t p x => by simp [z a t p]) (contract_homog _) (by ring)

theorem del_level : del e ∈ level n := sum_mem fun a _ =>
  homog_mul (l := 0) (wedge_homog _) (wd_homog (k := -isA (idx e a)) e fun t p x => by
    cases a <;> ext <;> simp [dir, p]) (by ring)

theorem theta_homog : theta e ∈ homog n 1 := sum_mem fun a _ =>
  homog_mul (wedge_homog _) (wd_homog (k := 1 - isA (idx e a)) e fun t p x => by
    cases a <;> ext <;> simp [slide, mul_left_comm]) (by ring)

theorem dY_mem_homog_one : wedgeDy e ∈ homog n 1 := wedgeOp_homog e fun a t _ x => by cases a <;> simp
theorem iY_mem_homog_neg_one : iY e ∈ homog n (-1) := contractOp_homog e fun a t _ x => by cases a <;> simp [timesG]

theorem gauge_level : (gauge.1 : FormOperator n) ∈ level n ∧ ((gauge⁻¹ : (FormOperator n)ˣ).1) ∈ level n := by
  have a (e) : tilt e βC (timesG dualP) ∈ level n :=
    homog_mul (l := 0) (wedgeOp_homog (k := 1) e fun a t _ x => by cases a <;> simp) (iY_mem_homog_neg_one e)
  have b (e) : tilt e dualP (timesG fun j => βC j - yC * dualP j) ∈ level n :=
    homog_mul (l := 0) (wedgeOp_homog (k := 0) e fun a t _ x => by cases a <;> simp)
      (contractOp_homog (k := 0) e fun a t _ x => by cases a <;> simp [timesG, mul_assoc, ← mul_sub, mul_sum])
  have c (e) : (gaugeOf e : (FormOperator n)ˣ).1 ∈ level n := mul_mem (add_mem (one_mem _) (a e)) (add_mem (one_mem _) (b e))
  have d (e) : (gaugeOf e : (FormOperator n)ˣ)⁻¹.1 ∈ level n := mul_mem (sub_mem (one_mem _) (b e)) (sub_mem (one_mem _) (a e))
  exact ⟨mul_mem (c _) (c _), mul_mem (d _) (d _)⟩

variable {t} in
theorem dil_mem {b : ℂ} {W : Forms n} (p : t ≠ 0) (h : W ∈ ideal n b 0) : dil t W ∈ ideal n b 0 := by
  refine (Submodule.span_le (p := (ideal n b 0).comap (dil t))).2 ?_ h
  rintro _ ⟨B, V, q, rfl⟩
  obtain ⟨k, m⟩ : ∃ k, B ∈ homog n k := by
    obtain e | e | e := q
    · exact ⟨0, mul_homog (by simp)⟩
    · exact ⟨1, mul_homog (by simp [mul_left_comm])⟩
    · exact ⟨1, dyWedgeOperator_eq (n := n) e ▸ homog_mul (mul_homog (k := 0) (by simp)) (dY_mem_homog_one e)⟩
  change dil t (B V) ∈ ideal n b 0
  exact m t p V ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨B, _, q, rfl⟩)

end FormsAsCovers.Infinity.Thom
