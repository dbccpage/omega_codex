import Mathlib
section

open scoped Matrix Classical
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) {a : ℕ}

theorem mul_lt_l {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hy) hx
theorem mul_lt_r {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

def Rb (b : Fin a → ℕ) : Subring (Matrix (Fin a) (Fin a) F) where
  carrier := {x | (∀ i j, w (x i j) ≤ 1) ∧ ∀ i j, b j < b i → w (x i j) < 1}
  mul_mem' := fun {x y} hx hy => by
    refine ⟨fun i j => ?_, fun i j h => ?_⟩ <;> rw [Matrix.mul_apply]
    · exact w.map_sum_le fun k _ => by rw [map_mul]; exact mul_le_one' (hx.1 _ _) (hy.1 _ _)
    · refine w.map_sum_lt one_ne_zero fun k _ => ?_
      rw [map_mul]
      rcases lt_or_ge (b k) (b i) with h' | h'
      · exact mul_lt_l (hx.2 _ _ h') (hy.1 _ _)
      · exact mul_lt_r (hx.1 _ _) (hy.2 _ _ (h.trans_le h'))
  one_mem' := ⟨fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h], fun i j h => by
    have : i ≠ j := fun e => by simp [e] at h
    simp [Matrix.one_apply, this]⟩
  add_mem' := fun {x y} hx hy => ⟨fun i j => w.map_add_le (hx.1 _ _) (hy.1 _ _),
    fun i j h => w.map_add_lt (hx.2 _ _ h) (hy.2 _ _ h)⟩
  zero_mem' := ⟨fun i j => by simp, fun i j _ => by simp⟩
  neg_mem' := fun {x} hx => ⟨fun i j => by simpa using hx.1 i j, fun i j h => by simpa using hx.2 i j h⟩

variable {w}
theorem mem_parahoricOrder {b : Fin a → ℕ} {x : Matrix (Fin a) (Fin a) F} : x ∈ Rb w b ↔
    (∀ i j, w (x i j) ≤ 1) ∧ ∀ i j, b j < b i → w (x i j) < 1 := Iff.rfl

theorem smul_mem_parahoricOrder {b : Fin a → ℕ} {x : Matrix (Fin a) (Fin a) F} {c : F} (hc : w c ≤ 1)
    (hx : x ∈ Rb w b) : c • x ∈ Rb w b :=
  ⟨fun i j => by simpa using mul_le_one' hc (hx.1 i j), fun i j h => by
    simpa using mul_lt_r hc (hx.2 i j h)⟩

theorem diagonal_mem_parahoricOrder {b : Fin a → ℕ} {t : Fin a → F} (ht : ∀ i, w (t i) ≤ 1) :
    Matrix.diagonal t ∈ Rb w b :=
  ⟨fun i j => by by_cases h : i = j <;> simp [Matrix.diagonal_apply, h, ht], fun i j h => by
    have : i ≠ j := fun e => by simp [e] at h
    simp [Matrix.diagonal_apply, this]⟩

section det
variable {n : Type} [Fintype n] [DecidableEq n]
def lft (x : Matrix n n F) (hx : ∀ i j, w (x i j) ≤ 1) : Matrix n n w.valuationSubring :=
  Matrix.of fun i j => ⟨x i j, hx i j⟩
theorem mapMatrix_integralLift (x : Matrix n n F) (hx : ∀ i j, w (x i j) ≤ 1) :
    w.valuationSubring.subtype.mapMatrix (lft x hx) = x := rfl
theorem det_integralLift (x : Matrix n n F) (hx : ∀ i j, w (x i j) ≤ 1) :
    ((lft x hx).det : F) = x.det := by
  conv_rhs => rw [← mapMatrix_integralLift x hx, ← RingHom.map_det]
  rfl
theorem det_le {x : Matrix n n F} (hx : ∀ i j, w (x i j) ≤ 1) : w x.det ≤ 1 := by
  rw [← det_integralLift x hx]; exact (lft x hx).det.2
theorem res_eq {x y : w.valuationSubring} :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ w ((x : F) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]; rfl
theorem det_congr {x y : Matrix n n F} (hx : ∀ i j, w (x i j) ≤ 1) (hy : ∀ i j, w (y i j) ≤ 1)
    (h : ∀ i j, w (x i j - y i j) < 1) : w (x.det - y.det) < 1 := by
  rw [← det_integralLift x hx, ← det_integralLift y hy, ← res_eq, RingHom.map_det, RingHom.map_det]
  congr 1; ext i j; exact res_eq.2 (h i j)
theorem exists_perm {x : Matrix n n F} (hx : ∀ i j, w (x i j) ≤ 1) (hd : w x.det = 1) :
    ∃ σ : Equiv.Perm n, ∀ i, w (x i (σ i)) = 1 := by
  by_contra h
  push Not at h
  refine absurd hd (ne_of_lt ?_)
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine w.map_sum_lt one_ne_zero fun σ _ => ?_
  obtain ⟨i, hi⟩ := h σ
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_lt_r ?_ (mul_lt_l (lt_of_le_of_ne (hx _ _) hi) (Finset.prod_le_one' fun j _ => hx _ _))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
end det

theorem eq_one_of_mul {x y : Γ} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 :=
  by_contra fun e => (mul_lt_l (lt_of_le_of_ne hx e) hy).ne h

theorem inv_mem_parahoricOrder {b : Fin a → ℕ} {x y : Matrix (Fin a) (Fin a) F} (hx : x ∈ Rb w b)
    (hd : w x.det = 1) (hy : y * x = 1) : y ∈ Rb w b := by
  set X := lft x hx.1
  have hu : IsUnit X.det := by
    by_contra h
    have := (Valuation.mem_maximalIdeal_iff (v := w) (a := X.det)).1 h
    rw [det_integralLift, hd] at this; exact lt_irrefl _ this
  have h1 : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hu
  have e : y = w.valuationSubring.subtype.mapMatrix X⁻¹ := by
    have h2 := congrArg w.valuationSubring.subtype.mapMatrix h1
    rw [map_mul, map_one, mapMatrix_integralLift] at h2
    exact (Matrix.left_inv_eq_left_inv hy h2)
  let r := (IsLocalRing.residue w.valuationSubring).mapMatrix (m := Fin a)
  have h3 : r X⁻¹ * r X = 1 := by rw [← map_mul, h1, map_one]
  let : Invertible (r X) := invertibleOfLeftInverse _ _ h3
  have h4 : (r X).BlockTriangular b := fun i j h => by
    have := (res_eq (x := X i j) (y := 0)).2 (by simpa [X, lft] using hx.2 i j h)
    rwa [map_zero] at this
  have h5 := Matrix.blockTriangular_inv_of_blockTriangular h4
  rw [Matrix.inv_eq_left_inv h3] at h5
  refine ⟨fun i j => by rw [e]; exact (X⁻¹ i j).2, fun i j h => ?_⟩
  have := (res_eq (x := X⁻¹ i j) (y := 0)).1 (by rw [map_zero]; exact h5 h)
  rw [e]; simpa using this

variable (w)
def ParahoricUnitGroup (b : Fin a → ℕ) : Subgroup (GL (Fin a) F) where
  carrier := {g | g.val ∈ Rb w b ∧ w g.val.det = 1}
  mul_mem' := fun {x y} hx hy => ⟨(Rb w b).mul_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
  one_mem' := ⟨(Rb w b).one_mem, by simp⟩
  inv_mem' := fun {x} hx => ⟨inv_mem_parahoricOrder hx.1 hx.2 x.inv_mul, by
    have := congrArg (fun y => w y.det) x.inv_mul
    simp only [Matrix.det_mul, map_mul, hx.2, Matrix.det_one, map_one, mul_one] at this
    exact this⟩
variable {w}
theorem mem_parahoricUnitGroup {b : Fin a → ℕ} {g : GL (Fin a) F} : g ∈ ParahoricUnitGroup w b ↔ g.val ∈ Rb w b ∧ w g.val.det = 1 :=
  Iff.rfl
theorem mem_Pb' {b : Fin a → ℕ} {g : GL (Fin a) F} : g ∈ ParahoricUnitGroup w b ↔
    (∀ i j, w (g.val i j) ≤ 1 ∧ w (g⁻¹.val i j) ≤ 1) ∧ ∀ i j, b j < b i → w (g.val i j) < 1 := by
  refine ⟨fun h => ⟨fun i j => ⟨h.1.1 i j, ((ParahoricUnitGroup w b).inv_mem h).1.1 i j⟩, h.1.2⟩,
    fun h => ⟨⟨fun i j => (h.1 i j).1, h.2⟩, ?_⟩⟩
  refine eq_one_of_mul (det_le fun i j => (h.1 i j).1) (det_le fun i j => (h.1 i j).2) ?_
  rw [← map_mul, ← Matrix.det_mul, g.mul_inv, Matrix.det_one, map_one]
theorem Pb_le_Pb_of_lt_imp_lt {b b' : Fin a → ℕ} (h : ∀ i j, b' j < b' i → b j < b i) : ParahoricUnitGroup w b ≤ ParahoricUnitGroup w b' :=
  fun _ hg => ⟨⟨hg.1.1, fun i j e => hg.1.2 i j (h i j e)⟩, hg.2⟩

theorem blk_mul {b : Fin a → ℕ} {x y : Matrix (Fin a) (Fin a) F} (hx : x ∈ Rb w b) (hy : y ∈ Rb w b)
    (c : ℕ) : w (((x * y).submatrix (fun i : {i // b i = c} => i.1) fun i : {i // b i = c} => i.1).det -
      (x.submatrix (fun i : {i // b i = c} => i.1) fun i : {i // b i = c} => i.1).det *
      (y.submatrix (fun i : {i // b i = c} => i.1) fun i : {i // b i = c} => i.1).det) < 1 := by
  rw [← Matrix.det_mul]
  refine det_congr (fun i j => ((Rb w b).mul_mem hx hy).1 _ _) (fun i j => ?_) fun i j => ?_
  · rw [Matrix.mul_apply]
    exact w.map_sum_le fun k _ => by rw [map_mul]; exact mul_le_one' (hx.1 _ _) (hy.1 _ _)
  · simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => b k = c), add_sub_cancel_left]
    refine w.map_sum_lt one_ne_zero fun k _ => ?_
    rw [map_mul]
    rcases lt_or_gt_of_ne k.2 with h | h
    · exact mul_lt_l (hx.2 _ _ (by rw [i.2]; exact h)) (hy.1 _ _)
    · exact mul_lt_r (hx.1 _ _) (hy.2 _ _ (by rw [j.2]; exact h))
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical
open Matrix
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}

def IsMonomialMatrix₃ (g : GL (Fin a) F) : Prop := ∃ π : Equiv.Perm (Fin a), ∀ i j, i ≠ π j → g.val i j = 0

def dg : (Fin a → Fˣ) →* GL (Fin a) F where
  toFun t := ⟨diagonal fun i => (t i : F), diagonal fun i => ((t i)⁻¹ : Fˣ),
    by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
  map_one' := Units.ext (by simp)
  map_mul' s t := Units.ext (by simp [diagonal_mul_diagonal])
theorem diagonalGL_val₂ (t : Fin a → Fˣ) : (dg t).val = diagonal fun i => (t i : F) := rfl

def pw (σ : Equiv.Perm (Fin a)) : GL (Fin a) F :=
  ⟨σ.permMatrix F, σ⁻¹.permMatrix F, by rw [← permMatrix_mul]; simp, by rw [← permMatrix_mul]; simp⟩
theorem permGL_apply (σ : Equiv.Perm (Fin a)) (i j : Fin a) :
    (pw σ : GL (Fin a) F).val i j = if σ i = j then 1 else 0 := by
  simp [pw, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
theorem permGL_mul (σ τ : Equiv.Perm (Fin a)) : (pw (σ * τ) : GL (Fin a) F) = pw τ * pw σ :=
  Units.ext (permMatrix_mul _ _)
theorem permGL_one : (pw 1 : GL (Fin a) F) = 1 := Units.ext permMatrix_one
theorem permGL_inv (σ : Equiv.Perm (Fin a)) : (pw σ⁻¹ : GL (Fin a) F) = (pw σ)⁻¹ := rfl
theorem valuation_det_permGL (σ : Equiv.Perm (Fin a)) : w (pw σ : GL (Fin a) F).val.det = 1 := by
  change w (σ.permMatrix F).det = 1
  rw [det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
theorem power_mem_aux {b : Fin a → ℕ} {σ : Equiv.Perm (Fin a)} :
    (pw σ : GL (Fin a) F) ∈ ParahoricUnitGroup w b ↔ ∀ i, b i ≤ b (σ i) := by
  refine ⟨fun h i => not_lt.1 fun e => ?_, fun h => ⟨⟨fun i j => ?_, fun i j e => ?_⟩, valuation_det_permGL σ⟩⟩
  · simpa [permGL_apply] using h.1.2 i (σ i) e
  · rw [permGL_apply]; split_ifs <;> simp
  · rw [permGL_apply, if_neg fun e' => absurd (h i) (by rw [e']; exact not_le.2 e)]; simp
theorem mn_pw_perm (σ : Equiv.Perm (Fin a)) : IsMonomialMatrix₃ (pw σ : GL (Fin a) F) :=
  ⟨σ⁻¹, fun i j h => by rw [permGL_apply, if_neg fun e => h (by simp [← e])]⟩
theorem mn_dg_units (t : Fin a → Fˣ) : IsMonomialMatrix₃ (dg t) := ⟨1, fun i j h => diagonal_apply_ne _ h⟩
theorem IsMonomialMatrix₃.mul {g g' : GL (Fin a) F} (h : IsMonomialMatrix₃ g) (h' : IsMonomialMatrix₃ g') : IsMonomialMatrix₃ (g * g') := by
  obtain ⟨π, h⟩ := h
  obtain ⟨π', h'⟩ := h'
  refine ⟨π * π', fun i j e => ?_⟩
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases e' : k = π' j
  · rw [h i k (by rw [e']; exact e), zero_mul]
  · rw [h' k j e', mul_zero]
theorem permGL_mul_diagonalGL (σ : Equiv.Perm (Fin a)) (t : Fin a → Fˣ) : pw σ * dg t = dg (t ∘ σ) * pw σ := by
  ext i j
  simp only [Units.val_mul, diagonalGL_val₂, mul_diagonal, diagonal_mul, permGL_apply]
  split_ifs with h
  · subst h; simp
  · simp
theorem IsMonomialMatrix₃.conj {g : GL (Fin a) F} (h : IsMonomialMatrix₃ g) : ∃ π : Equiv.Perm (Fin a), ∀ d : Fin a → F,
    g⁻¹.val * diagonal d * g.val = diagonal (d ∘ π) := by
  obtain ⟨π, h⟩ := h
  refine ⟨π, fun d => ?_⟩
  have : diagonal d * g.val = g.val * diagonal (d ∘ π) := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases e : i = π j
    · simp [e, mul_comm]
    · simp [h i j e]
  rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, g.inv_mul, Matrix.one_mul]

variable (w) in
def ConjDiagonalMemOrder (b : Fin a → ℕ) (h : GL (Fin a) F) : Prop :=
  ∀ d : Fin a → F, (∀ i, w (d i) ≤ 1) → h⁻¹.val * diagonal d * h.val ∈ Rb w b

theorem IsMonomialMatrix₃.df {g : GL (Fin a) F} (h : IsMonomialMatrix₃ g) (b : Fin a → ℕ) : ConjDiagonalMemOrder w b g := fun d hd => by
  obtain ⟨π, e⟩ := h.conj
  rw [e]; exact diagonal_mem_parahoricOrder fun i => hd _
theorem ConjDiagonalMemOrder.conjDiagonalMemOrder_of_monomial_mul {b : Fin a → ℕ} {g h : GL (Fin a) F} (hg : IsMonomialMatrix₃ g) (H : ConjDiagonalMemOrder w b (g * h)) : ConjDiagonalMemOrder w b h :=
  fun d hd => by
  obtain ⟨π, e⟩ := hg.conj
  have := H (d ∘ π.symm) fun i => hd _
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul] at this
  have e' := e (d ∘ π.symm)
  rw [show (d ∘ π.symm) ∘ π = d from funext fun i => by simp] at e'
  rw [← e']; simpa only [Matrix.mul_assoc] using this
theorem ConjDiagonalMemOrder.mul {b : Fin a → ℕ} {h p : GL (Fin a) F} (H : ConjDiagonalMemOrder w b h) (hp : p ∈ ParahoricUnitGroup w b) :
    ConjDiagonalMemOrder w b (h * p) := fun d hd => by
  have := (Rb w b).mul_mem ((Rb w b).mul_mem ((ParahoricUnitGroup w b).inv_mem hp).1 (H d hd)) hp.1
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  simpa only [Matrix.mul_assoc] using this
theorem ConjDiagonalMemOrder.of_eq {b : Fin a → ℕ} {h h' : GL (Fin a) F} (H : ConjDiagonalMemOrder w b h)
    (e : (h : GL (Fin a) F ⧸ ParahoricUnitGroup w b) = h') : ConjDiagonalMemOrder w b h' := by
  have := H.mul (QuotientGroup.eq.1 e); rwa [mul_inv_cancel_left] at this
theorem single_le (i j : Fin a) : w ((Pi.single i 1 : Fin a → F) j) ≤ 1 := by
  by_cases e : j = i <;> simp [Pi.single_apply, e]
theorem df_of_single {b : Fin a → ℕ} {h : GL (Fin a) F}
    (H : ∀ i, h⁻¹.val * diagonal (Pi.single i 1) * h.val ∈ Rb w b) : ConjDiagonalMemOrder w b h := fun d hd => by
  have : diagonal d = ∑ i, d i • diagonal (Pi.single i (1 : F)) := by
    ext i j
    by_cases e : i = j <;> simp [Matrix.sum_apply, diagonal_apply, e, Pi.single_apply]
  rw [this, Finset.mul_sum, Finset.sum_mul]
  refine (Rb w b).sum_mem fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact smul_mem_parahoricOrder (hd i) (H i)
theorem det_conj (h x : GL (Fin a) F) : (h⁻¹ * x * h).val.det = x.val.det := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul, h.inv_mul, det_one,
    one_mul]
theorem valuation_det_diagonalGL {t : Fin a → Fˣ} (ht : ∀ i, w (t i) = 1) : w (dg t).val.det = 1 := by
  simp [diagonalGL_val₂, ht]
theorem diagonalGL_mem_parahoricUnitGroup_iff {b : Fin a → ℕ} {t : Fin a → Fˣ} : dg t ∈ ParahoricUnitGroup w b ↔ ∀ i, w (t i) = 1 := by
  refine ⟨fun h i => ?_, fun ht => ⟨diagonal_mem_parahoricOrder fun i => (ht i).le, valuation_det_diagonalGL ht⟩⟩
  have h1 := h.1.1 i i
  have h2 := ((ParahoricUnitGroup w b).inv_mem h).1.1 i i
  rw [← map_inv] at h2
  simp only [diagonalGL_val₂, diagonal_apply_eq] at h1 h2
  refine eq_one_of_mul h1 h2 (by rw [← map_mul]; simp)
theorem ConjDiagonalMemOrder.conj {b : Fin a → ℕ} {h : GL (Fin a) F} (H : ConjDiagonalMemOrder w b h) {t : Fin a → Fˣ}
    (ht : ∀ i, w (t i) = 1) : h⁻¹ * dg t * h ∈ ParahoricUnitGroup w b :=
  ⟨H _ fun i => (ht i).le, by rw [det_conj, valuation_det_diagonalGL ht]⟩

theorem ConjDiagonalMemOrder.perm {b b' : Fin a → ℕ} {u n : GL (Fin a) F} (hu : u ∈ ParahoricUnitGroup w b') (hn : IsMonomialMatrix₃ n)
    (H : ConjDiagonalMemOrder w b (u * n)) : ∃ σ : Equiv.Perm (Fin a), (∀ i, b' i ≤ b' (σ i)) ∧
      ((u * n : GL (Fin a) F) : GL (Fin a) F ⧸ ParahoricUnitGroup w b) = (pw σ * n : GL (Fin a) F) := by
  obtain ⟨σ, hσ⟩ := exists_perm hu.1.1 hu.2
  refine ⟨σ, fun i => not_lt.1 fun e => (hu.1.2 _ _ e).ne (hσ i), QuotientGroup.eq.2 ?_⟩
  let t : Fin a → Fˣ := fun i => Units.mk0 (u.val i (σ i)) fun e => by simpa [e] using hσ i
  have ht : ∀ i, w (t i) = 1 := hσ
  have e : (dg t * pw σ).val =
      ∑ i, diagonal (Pi.single i 1) * u.val * diagonal (Pi.single (σ i) 1) := by
    ext i j
    simp only [Units.val_mul, diagonalGL_val₂, diagonal_mul, mul_diagonal, permGL_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single i (fun k _ e => by simp [Pi.single_apply, e.symm]) (by simp)]
    by_cases e : σ i = j
    · simp [← e, t]
    · simp [e, Pi.single_apply, Ne.symm e]
  have z : (u * n)⁻¹ * (dg t * pw σ) * n ∈ ParahoricUnitGroup w b := by
    constructor
    · rw [Units.val_mul, Units.val_mul, e, Finset.mul_sum, Finset.sum_mul]
      refine (Rb w b).sum_mem fun i _ => ?_
      have := (Rb w b).mul_mem (H _ (single_le i)) (hn.df b _ (single_le (w := w) (σ i)))
      rw [Units.val_mul] at this
      simpa only [Matrix.mul_assoc, Units.mul_inv_cancel_left] using this
    · rw [show (u * n)⁻¹ * (dg t * pw σ) * n = n⁻¹ * (u⁻¹ * dg t * pw σ) * n by group, det_conj]
      simp only [Units.val_mul, det_mul, map_mul, valuation_det_permGL, valuation_det_diagonalGL ht, ((ParahoricUnitGroup w b').inv_mem hu).2, mul_one]
  have := (ParahoricUnitGroup w b).mul_mem z ((ParahoricUnitGroup w b).inv_mem ((((mn_pw_perm σ).mul hn).df b).conj ht))
  convert this using 1; group

theorem perm_eq_one {σ : Equiv.Perm (Fin a)} (h : ∀ i : Fin a, i.val ≤ (σ i).val) : σ = 1 := by
  have : ∑ i : Fin a, i.val = ∑ i, (σ i).val := (Equiv.sum_comp σ fun i : Fin a => i.val).symm
  exact Equiv.ext fun i =>
    Fin.ext ((Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 this i (Finset.mem_univ i)).symm
theorem perm_blk {b : Fin a → ℕ} {σ : Equiv.Perm (Fin a)} (h : ∀ i, b i ≤ b (σ i)) (i : Fin a) :
    b (σ i) = b i :=
  ((Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 (Equiv.sum_comp σ b).symm i (Finset.mem_univ i)).symm
theorem ConjDiagonalMemOrder.uniq {b : Fin a → ℕ} {u n : GL (Fin a) F} (hu : u ∈ ParahoricUnitGroup w fun i : Fin a => i.val) (hn : IsMonomialMatrix₃ n)
    (H : ConjDiagonalMemOrder w b (u * n)) : ((u * n : GL (Fin a) F) : GL (Fin a) F ⧸ ParahoricUnitGroup w b) = n := by
  obtain ⟨σ, h, e⟩ := H.perm hu hn
  rw [e, perm_eq_one h, permGL_one, one_mul]
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical
open Matrix
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}

def isPivotColumn₂ (x : Matrix (Fin a) (Fin a) F) (j : Fin a) : Prop :=
  ∃ i, x i j ≠ 0 ∧ (∀ i', i' ≠ i → x i' j = 0) ∧ ∀ j', j' ≠ j → x i j' = 0

theorem entry_eq_zero_of_piv {x : Matrix (Fin a) (Fin a) F} {i0 j0 j : Fin a} (h : isPivotColumn₂ x j) (h0 : x i0 j0 ≠ 0)
    (hj : j ≠ j0) : x i0 j = 0 := by
  obtain ⟨i1, -, h2, h3⟩ := h
  by_contra e
  exact h0 (by rw [show i0 = i1 from by_contra fun e' => e (h2 _ e')]; exact h3 _ (Ne.symm hj))

theorem mn_of_forall_piv (g : GL (Fin a) F) (h : ∀ j, isPivotColumn₂ g.val j) : IsMonomialMatrix₃ g := by
  choose p hp using h
  have inj : Function.Injective p := fun j j' e => by
    by_contra ne
    exact (hp j').1 (by rw [← e]; exact (hp j).2.2 _ (Ne.symm ne))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 inj), fun i j e => (hp j).2.1 _ e⟩

abbrev Iw' (a : ℕ) := ParahoricUnitGroup w fun i : Fin a => i.val

def uL (c : Fin a → F) (i0 : Fin a) (hc : c i0 = 0) (s : F) : GL (Fin a) F :=
  ⟨1 + s • vecMulVec c (Pi.single i0 1), 1 - s • vecMulVec c (Pi.single i0 1), by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, sub_mul, mul_sub, add_mul,
      mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.one_apply, hc],
   by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, sub_mul, mul_sub, add_mul,
      mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.one_apply, hc]⟩
theorem uL_apply (c : Fin a → F) (i0 : Fin a) (hc : c i0 = 0) (s : F) (i k : Fin a) :
    (uL c i0 hc s).val i k = (if i = k then 1 else 0) + if k = i0 then s * c i else 0 := by
  simp [uL, vecMulVec_apply, Pi.single_apply, Matrix.one_apply]
theorem uL_inv_eq_uL_neg (c : Fin a → F) (i0 : Fin a) (hc : c i0 = 0) (s : F) :
    (uL c i0 hc s)⁻¹ = uL c i0 hc (-s) := Units.ext (by simp [uL, sub_eq_add_neg])
theorem rowOperation_mem_iwahori (c : Fin a → F) (i0 : Fin a) (hc : c i0 = 0) (hle : ∀ i, w (c i) ≤ 1)
    (hlt : ∀ i, i0 < i → w (c i) < 1) (s : F) (hs : w s = 1) : uL c i0 hc s ∈ Iw' (w := w) a := by
  have key : ∀ s : F, w s = 1 → ∀ i k, w ((uL c i0 hc s).val i k) ≤ 1 ∧
      (k.val < i.val → w ((uL c i0 hc s).val i k) < 1) := fun s hs i k => by
    rw [uL_apply]
    by_cases e : k = i0
    · subst e
      by_cases e' : i = k
      · subst e'; simp [hc]
      · simp only [e', if_false, zero_add, if_true, map_mul, hs, one_mul]
        exact ⟨hle i, fun h => hlt i h⟩
    · simp only [e, if_false, add_zero]
      by_cases e' : i = k
      · subst e'; simp
      · simp [e']
  rw [mem_Pb']
  refine ⟨fun i k => ⟨(key s hs i k).1, ?_⟩, fun i k h => (key s hs i k).2 h⟩
  rw [uL_inv_eq_uL_neg]; exact (key (-s) (by simpa using hs) i k).1

def uR (r : Fin a → F) (j0 : Fin a) (hr : r j0 = 0) (s : F) : GL (Fin a) F :=
  ⟨1 + s • vecMulVec (Pi.single j0 1) r, 1 - s • vecMulVec (Pi.single j0 1) r, by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, sub_mul, mul_sub, add_mul,
      mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.one_apply, hr],
   by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, sub_mul, mul_sub, add_mul,
      mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.one_apply, hr]⟩
theorem uR_val_apply (r : Fin a → F) (j0 : Fin a) (hr : r j0 = 0) (s : F) (k j : Fin a) :
    (uR r j0 hr s).val k j = (if k = j then 1 else 0) + if k = j0 then s * r j else 0 := by
  simp [uR, vecMulVec_apply, Pi.single_apply, Matrix.one_apply]
theorem uR_inv_eq_uR_neg (r : Fin a → F) (j0 : Fin a) (hr : r j0 = 0) (s : F) :
    (uR r j0 hr s)⁻¹ = uR r j0 hr (-s) := Units.ext (by simp [uR, sub_eq_add_neg])
theorem uR_mem_Iw_of_valuation (r : Fin a → F) (j0 : Fin a) (hr : r j0 = 0) (hle : ∀ j, w (r j) ≤ 1)
    (hlt : ∀ j, j < j0 → w (r j) < 1) (s : F) (hs : w s = 1) : uR r j0 hr s ∈ Iw' (w := w) a := by
  have key : ∀ s : F, w s = 1 → ∀ k j, w ((uR r j0 hr s).val k j) ≤ 1 ∧
      (j.val < k.val → w ((uR r j0 hr s).val k j) < 1) := fun s hs k j => by
    rw [uR_val_apply]
    by_cases e : k = j0
    · subst e
      by_cases e' : k = j
      · subst e'; simp [hr]
      · simp only [e', if_false, zero_add, if_true, map_mul, hs, one_mul]
        exact ⟨hle j, fun h => hlt j h⟩
    · simp only [e, if_false, add_zero]
      by_cases e' : k = j
      · subst e'; simp
      · simp [e']
  rw [mem_Pb']
  refine ⟨fun i k => ⟨(key s hs i k).1, ?_⟩, fun i k h => (key s hs i k).2 h⟩
  rw [uR_inv_eq_uR_neg]; exact (key (-s) (by simpa using hs) i k).1
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical
open Matrix
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}

theorem uL_neg_one_mul_apply (c : Fin a → F) (i0 : Fin a) (hc : c i0 = 0) (x : Matrix (Fin a) (Fin a) F) (i j) :
    ((uL c i0 hc (-1)).val * x) i j = x i j - c i * x i0 j := by
  simp only [mul_apply, uL_apply, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem mul_columnOperation_apply (r : Fin a → F) (j0 : Fin a) (hr : r j0 = 0) (x : Matrix (Fin a) (Fin a) F) (i j) :
    (x * (uR r j0 hr (-1)).val) i j = x i j - x i j0 * r j := by
  simp only [mul_apply, uR_val_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem dc1 {z m : F} (hm : m ≠ 0) : z - m * (z / m) = 0 := by field_simp; ring
theorem dc2 {z m : F} (hm : m ≠ 0) : z - z / m * m = 0 := by field_simp; ring
theorem le_of_lex {x y : Γ} {m n : ℤ} (h : toLex (x, m) ≤ toLex (y, n)) :
    x < y ∨ (x = y ∧ m ≤ n) := Prod.Lex.toLex_le_toLex.1 h

theorem valuation_div_le_one {z m : F} (hm : m ≠ 0) (h : w z ≤ w m) : w (z / m) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero w).2 hm))]; exact h
theorem valuation_div_lt_one {z m : F} (hm : m ≠ 0) (h : w z < w m) : w (z / m) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero w).2 hm))]; exact h

theorem bruhat_step (g : GL (Fin a) F) (j1 : Fin a) (hj1 : ¬ isPivotColumn₂ g.val j1) :
    ∃ L ∈ Iw' (w := w) a, ∃ U ∈ Iw' (w := w) a,
      (Finset.univ.filter fun j => ¬ isPivotColumn₂ (L * g * U).val j) ⊂
        Finset.univ.filter fun j => ¬ isPivotColumn₂ g.val j := by
  set x := g.val with hx
  have hdet : x.det ≠ 0 := fun e => by
    have := congrArg det g.mul_inv
    rw [det_mul, ← hx, e, zero_mul, det_one] at this; exact zero_ne_one this
  obtain ⟨i2, hi2⟩ : ∃ i, x i j1 ≠ 0 := by
    by_contra h; push Not at h; exact hdet (det_eq_zero_of_column_eq_zero j1 h)
  set s := Finset.univ.filter fun p : Fin a × Fin a => ¬ isPivotColumn₂ x p.2 ∧ x p.1 p.2 ≠ 0
  obtain ⟨⟨i0, j0⟩, hp0, hmax⟩ := s.exists_max_image
    (fun p => toLex (w (x p.1 p.2), (p.1 : ℤ) - p.2)) ⟨(i2, j1), by simp [s, hj1, hi2]⟩
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hmax
  obtain ⟨hpiv0, hm⟩ := hp0
  set m := x i0 j0
  have hmax' : ∀ i j, ¬ isPivotColumn₂ x j → x i j ≠ 0 → w (x i j) < w m ∨
      (w (x i j) = w m ∧ (i : ℤ) - j ≤ i0 - j0) := fun i j h1 h2 =>
    le_of_lex (hmax (i, j) ⟨h1, h2⟩)
  let c : Fin a → F := fun i => if i = i0 then 0 else x i j0 / m
  let r : Fin a → F := fun j => if j = j0 then 0 else x i0 j / m
  have hc0 : c i0 = 0 := by simp [c]
  have hr0 : r j0 = 0 := by simp [r]
  have hxr : ∀ j, j ≠ j0 → x i0 j ≠ 0 → ¬ isPivotColumn₂ x j := fun j hj h hp => h (entry_eq_zero_of_piv hp hm hj)
  have hL : uL c i0 hc0 (-1) ∈ Iw' (w := w) a := by
    refine rowOperation_mem_iwahori c i0 hc0 (fun i => ?_) (fun i hi => ?_) _ (by simp)
    · simp only [c]; split_ifs; · simp
      by_cases h : x i j0 = 0; · simp [h]
      rcases hmax' i j0 hpiv0 h with h' | h'
      · exact valuation_div_le_one hm h'.le
      · exact valuation_div_le_one hm h'.1.le
    · simp only [c, if_neg (ne_of_gt hi)]
      by_cases h : x i j0 = 0; · simp [h]
      rcases hmax' i j0 hpiv0 h with h' | h'
      · exact valuation_div_lt_one hm h'
      · have : (i : ℤ) ≤ i0 := by linarith [h'.2]
        exact absurd hi (not_lt.2 (by exact_mod_cast this))
  have hU : uR r j0 hr0 (-1) ∈ Iw' (w := w) a := by
    refine uR_mem_Iw_of_valuation r j0 hr0 (fun j => ?_) (fun j hj => ?_) _ (by simp)
    · simp only [r]; split_ifs with hj; · simp
      by_cases h : x i0 j = 0; · simp [h]
      rcases hmax' i0 j (hxr j hj h) h with h' | h'
      · exact valuation_div_le_one hm h'.le
      · exact valuation_div_le_one hm h'.1.le
    · simp only [r, if_neg (ne_of_lt hj)]
      by_cases h : x i0 j = 0; · simp [h]
      rcases hmax' i0 j (hxr j (ne_of_lt hj) h) h with h' | h'
      · exact valuation_div_lt_one hm h'
      · have : (j0 : ℤ) ≤ j := by linarith [h'.2]
        exact absurd hj (not_lt.2 (by exact_mod_cast this))
  refine ⟨_, hL, _, hU, ?_⟩
  set y := (uL c i0 hc0 (-1) * g * uR r j0 hr0 (-1)).val
  have hy : ∀ i j, y i j = if i = i0 then (if j = j0 then m else 0) else x i j - c i * x i0 j := by
    intro i j
    simp only [y, Units.val_mul, mul_columnOperation_apply, uL_neg_one_mul_apply, ← hx]
    by_cases hi : i = i0
    · subst hi
      by_cases hj : j = j0
      · subst hj; simp [hc0, hr0, m]
      · simp [hc0, hj, r, m]; exact dc1 hm
    · simp only [if_neg hi, c, r]
      by_cases hj : j = j0
      · subst hj; simp [m]
      · simp [hj, m]; exact Or.inl (dc2 hm)
  have pres : ∀ j, isPivotColumn₂ x j → isPivotColumn₂ y j := by
    rintro j ⟨i1, h1, h2, h3⟩
    have hj : j ≠ j0 := fun e => hpiv0 (e ▸ ⟨i1, h1, h2, h3⟩)
    have hi1 : i1 ≠ i0 := fun e => hm (by show x i0 j0 = 0; rw [← e]; exact h3 j0 (Ne.symm hj))
    have col : ∀ i, y i j = x i j := fun i => by
      rw [hy]
      by_cases hi : i = i0
      · subst hi; simp [hj, entry_eq_zero_of_piv ⟨i1, h1, h2, h3⟩ hm hj]
      · simp [hi, entry_eq_zero_of_piv ⟨i1, h1, h2, h3⟩ hm hj]
    have row : ∀ j', y i1 j' = x i1 j' := fun j' => by
      rw [hy, if_neg hi1]; simp [c, hi1, h3 j0 (Ne.symm hj)]
    exact ⟨i1, by rw [col]; exact h1, fun i' e => by rw [col]; exact h2 i' e,
      fun j' e => by rw [row]; exact h3 j' e⟩
  have new : isPivotColumn₂ y j0 := ⟨i0, by rw [hy]; simpa using hm, fun i' e => by
    rw [hy, if_neg e]; simp [c, e]; exact dc2 hm, fun j' e => by rw [hy]; simp [e]⟩
  rw [Finset.ssubset_iff_of_subset (fun j => by simpa using mt (pres j))]
  exact ⟨j0, by simpa using hpiv0, by simpa using new⟩

theorem bruhat (g : GL (Fin a) F) : ∃ u ∈ Iw' (w := w) a, ∃ n, IsMonomialMatrix₃ n ∧ ∃ v ∈ Iw' (w := w) a,
    g = u * n * v := by
  induction h : (Finset.univ.filter fun j => ¬ isPivotColumn₂ g.val j).card using Nat.strong_induction_on
    generalizing g with
  | _ k ih =>
  by_cases hp : ∀ j, isPivotColumn₂ g.val j
  · exact ⟨1, one_mem _, g, mn_of_forall_piv g hp, 1, one_mem _, by simp⟩
  push Not at hp
  obtain ⟨j1, hj1⟩ := hp
  obtain ⟨L, hL, U, hU, hs⟩ := bruhat_step (w := w) g j1 hj1
  obtain ⟨u, hu, n, hn, v, hv, e⟩ := ih _ (h ▸ Finset.card_lt_card hs) _ rfl
  refine ⟨L⁻¹ * u, mul_mem (inv_mem hL) hu, n, hn, v * U⁻¹, mul_mem hv (inv_mem hU), ?_⟩
  rw [show g = L⁻¹ * (L * g * U) * U⁻¹ by group, e]; group
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical
open Matrix MulAction
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section

theorem card_dvd {G T Z : Type} [Group G] [CommGroup T] [MulAction G Z] (δ : T →* G) (d : ℕ)
    (s s0 : Finset Z) (hst : ∀ t, ∀ z ∈ s, z ∉ s0 → δ t • z ∈ s ∧ δ t • z ∉ s0)
    (hd : ∀ z ∈ s, z ∉ s0 → d ∣ ((stabilizer G z).comap δ).index) : d ∣ (s \ s0).card := by
  letI : MulAction T Z := MulAction.compHom Z δ
  have hst' : ∀ (t : T), ∀ z ∈ s \ s0, t • z ∈ s \ s0 := fun t z hz => by
    rw [Finset.mem_sdiff] at hz ⊢; exact hst t z hz.1 hz.2
  let q : Z → orbitRel.Quotient T Z := fun z => Quotient.mk _ z
  rw [Finset.card_eq_sum_card_image q]
  refine Finset.dvd_sum fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  have e : (((s \ s0).filter fun z' => q z' = q z : Finset Z) : Set Z) = orbit T z := by
    ext z'
    simp only [Finset.coe_filter, Set.mem_setOf_eq, q, Quotient.eq, orbitRel_apply]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨t, rfl⟩ := h
    exact hst' t z hz
  rw [← Set.ncard_coe_finset, e, ← index_stabilizer]
  have := hd z (Finset.mem_sdiff.1 hz).1 (Finset.mem_sdiff.1 hz).2
  have e2 : stabilizer T z = (stabilizer G z).comap δ := by ext t; rfl
  rw [e2]; exact this

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) {a : ℕ}
abbrev U1 := w.valuationSubring.unitGroup
def dT : (Fin a → U1 w) →* GL (Fin a) F := dg.comp (MonoidHom.compLeft (U1 w).subtype (Fin a))
def dq : ℕ := ((w.valuationSubring.principalUnitGroup).comap (U1 w).subtype).index
variable {w}
theorem unitTorus_val (t : Fin a → U1 w) : (dT w t).val = diagonal fun i => ((t i : Fˣ) : F) := rfl
theorem U1_v (t : U1 w) : w ((t : Fˣ) : F) = 1 := (Valuation.mem_unitGroup_iff _ w (t : Fˣ)).1 t.2
theorem unitTorus_mem_parahoricUnitGroup (b : Fin a → ℕ) (t : Fin a → U1 w) : dT w t ∈ ParahoricUnitGroup w b := diagonalGL_mem_parahoricUnitGroup_iff.2 fun i => U1_v (t i)
theorem dT_smul_coset_eq_of_Df {b : Fin a → ℕ} {n : GL (Fin a) F} (hn : ConjDiagonalMemOrder w b n) (t : Fin a → U1 w) :
    dT w t • (n : GL (Fin a) F ⧸ ParahoricUnitGroup w b) = n := by
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
  have := (ParahoricUnitGroup w b).inv_mem (hn.conj (t := fun i => (t i : Fˣ)) fun i => U1_v (t i))
  have e : dT w t = dg (fun i => (t i : Fˣ)) := rfl
  rw [e]; simpa [mul_assoc] using this

theorem dvd_of_not_df {b : Fin a → ℕ} {h : GL (Fin a) F} (H : ¬ ConjDiagonalMemOrder w b h) :
    dq w ∣ ((stabilizer (GL (Fin a) F) (h : GL (Fin a) F ⧸ ParahoricUnitGroup w b)).comap (dT w)).index := by
  obtain ⟨i, hi⟩ : ∃ i, h⁻¹.val * diagonal (Pi.single i 1) * h.val ∉ Rb w b := by
    by_contra e; push Not at e; exact H (df_of_single e)
  set S := (stabilizer (GL (Fin a) F) (h : GL (Fin a) F ⧸ ParahoricUnitGroup w b)).comap (dT w)
  let φ : U1 w →* (Fin a → U1 w) := MonoidHom.mulSingle (fun _ : Fin a => U1 w) i
  have hle : S.comap φ ≤ (w.valuationSubring.principalUnitGroup).comap (U1 w).subtype := by
    intro t ht
    simp only [Subgroup.mem_comap, S, mem_stabilizer_iff, MulAction.Quotient.smul_mk,
      QuotientGroup.eq] at ht
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, ValuationSubring.mem_principalUnitGroup_iff]
    by_contra hv
    have hv' : w (((t : Fˣ) : F) - 1) ≥ 1 := by
      rw [← Valuation.isEquiv_valuation_valuationSubring w |>.lt_one_iff_lt_one] at hv ; exact not_lt.1 hv
    have ht2 := (ParahoricUnitGroup w b).inv_mem ht
    simp only [_root_.mul_inv_rev, inv_inv] at ht2
    have ht' := (Rb w b).sub_mem (ht2.1) (Rb w b).one_mem
    have e : ((h⁻¹ * (dT w (φ t) * h)).val - 1 : Matrix (Fin a) (Fin a) F) =
        (((t : Fˣ) : F) - 1) • (h⁻¹.val * diagonal (Pi.single i 1) * h.val) := by
      have : (dT w (φ t)).val = 1 + (((t : Fˣ) : F) - 1) • diagonal (Pi.single i 1) := by
        ext j k
        by_cases e : j = k
        · subst e; by_cases e' : j = i
          · subst e'; simp [unitTorus_val, φ]
          · simp [unitTorus_val, φ, e', Pi.mulSingle_apply, Pi.single_apply]
        · simp [unitTorus_val, φ, e]
      rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h.inv_mul,
        add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_eq_mul, e] at ht'
    have h0 : ((t : Fˣ) : F) - 1 ≠ 0 := fun e0 => by rw [e0, map_zero] at hv'; exact not_le.2 zero_lt_one hv'
    refine hi ?_
    have := smul_mem_parahoricOrder (c := (((t : Fˣ) : F) - 1)⁻¹) ?_ ht'
    · rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
    · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hv'
  haveI := S.normal_of_comm
  calc dq w ∣ (S.comap φ).index := Subgroup.index_dvd_of_le hle
    _ = S.relIndex φ.range := Subgroup.index_comap S φ
    _ ∣ S.index := Subgroup.relIndex_dvd_index_of_normal _ _
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical
open Matrix MulAction
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}
  {b : Fin a → ℕ}

variable (w) in
def iwahoriOrbit₂ (x : GL (Fin a) F ⧸ ParahoricUnitGroup w b) : Set (GL (Fin a) F ⧸ ParahoricUnitGroup w b) :=
  {y | ∃ u ∈ Iw' (w := w) a, u • x = y}
theorem mem_iwahoriOrbit_symm {x y : GL (Fin a) F ⧸ ParahoricUnitGroup w b} : x ∈ iwahoriOrbit₂ w y ↔ y ∈ iwahoriOrbit₂ w x := by
  constructor <;> rintro ⟨u, hu, rfl⟩ <;> exact ⟨u⁻¹, inv_mem hu, by rw [inv_smul_smul]⟩

theorem count {Z : Type} [MulAction (GL (Fin a) F) Z] (φ : Z → GL (Fin a) F ⧸ ParahoricUnitGroup w b)
    (hφ : ∀ (g : GL (Fin a) F) z, φ (g • z) = g • φ z) (hIP : Iw' (w := w) a ≤ ParahoricUnitGroup w b) (s s0 : Finset Z)
    (hs : ∀ u : GL (Fin a) F, u ∈ Iw' (w := w) a → ∀ z ∈ s, u • z ∈ s) (hs0 : s0 ⊆ s) (h0 : ∀ z ∈ s0, ∃ n : GL (Fin a) F, IsMonomialMatrix₃ n ∧ φ z = n)
    (hfix : ∀ z ∈ s0, ∀ t : Fin a → U1 w, dT w t • z = z)
    (hdiv : ∀ z ∈ s, z ∉ s0 → dq w ∣ ((stabilizer (GL (Fin a) F) z).comap (dT w)).index)
    (A : Type) [CommRing A] (hq : (dq w : A) = 0) (x : GL (Fin a) F ⧸ ParahoricUnitGroup w b) :
    ((s.filter (φ · = x)).card : A) = (s0.filter fun z => φ z ∈ iwahoriOrbit₂ w x).card := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u, hu, n, hn, v, hv, rfl⟩ := bruhat (w := w) g
  have ex : ((u * n * v : GL (Fin a) F) : GL (Fin a) F ⧸ ParahoricUnitGroup w b) = u • (n : GL (Fin a) F ⧸ ParahoricUnitGroup w b) := by
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]; convert inv_mem (hIP hv) using 1; rw [smul_eq_mul]; group
  rw [ex]
  have hIP' : ∀ t, dT w t ∈ Iw' (w := w) a := fun t => unitTorus_mem_parahoricUnitGroup _ t
  have e1 : (s.filter (φ · = u • (n : GL (Fin a) F ⧸ ParahoricUnitGroup w b))).card =
      (s.filter (φ · = (n : GL (Fin a) F ⧸ ParahoricUnitGroup w b))).card := by
    refine Finset.card_nbij' (u⁻¹ • ·) (u • ·) (fun z hz => ?_) (fun z hz => ?_)
      (fun z _ => smul_inv_smul u z) (fun z _ => inv_smul_smul u z)
    · simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz ⊢
      exact ⟨hs _ (inv_mem hu) _ hz.1, by rw [hφ, hz.2, inv_smul_smul]⟩
    · simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz ⊢
      exact ⟨hs _ hu _ hz.1, by rw [hφ, hz.2]⟩
  set s' := s.filter (φ · = (n : GL (Fin a) F ⧸ ParahoricUnitGroup w b))
  set s0' := s0.filter (φ · = (n : GL (Fin a) F ⧸ ParahoricUnitGroup w b))
  have hsub : s0' ⊆ s' := fun z hz => by
    simp only [s0', s', Finset.mem_filter] at hz ⊢
    exact ⟨hs0 hz.1, hz.2⟩
  have hfixn : ∀ t, dT w t • (n : GL (Fin a) F ⧸ ParahoricUnitGroup w b) = n := dT_smul_coset_eq_of_Df (hn.df b)
  have hd := card_dvd (dT w) (dq w) s' s0' (fun t z hz hz0 => by
      simp only [s0', s', Finset.mem_filter, not_and] at hz hz0 ⊢
      have hz0' : z ∉ s0 := fun h => hz0 h hz.2
      refine ⟨⟨hs _ (hIP' t) _ hz.1, by rw [hφ, hz.2, hfixn]⟩, fun h _ => hz0' ?_⟩
      have := hfix _ h t⁻¹
      rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at this
      rw [this]; exact h)
    (fun z hz hz0 => by
      simp only [s0', s', Finset.mem_filter, not_and] at hz hz0
      exact hdiv z hz.1 fun h => hz0 h hz.2)
  obtain ⟨k, hk⟩ := hd
  rw [e1, ← Finset.card_sdiff_add_card_eq_card hsub, Nat.cast_add, hk, Nat.cast_mul, hq, zero_mul,
    zero_add]
  congr 2
  refine Finset.filter_congr fun z hz => ⟨fun e => ⟨u⁻¹, inv_mem hu, by rw [e, inv_smul_smul]⟩, ?_⟩
  rintro ⟨u', hu', e⟩
  obtain ⟨n', hn', e'⟩ := h0 z hz
  rw [e', smul_smul, MulAction.Quotient.smul_mk] at e
  rw [e', ← ConjDiagonalMemOrder.uniq (mul_mem hu' hu) hn (ConjDiagonalMemOrder.of_eq (hn'.df b) e.symm), ← e]; rfl
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical
open Matrix MulAction
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}
  {b : Fin a → ℕ}

theorem red_sum {Z : Type} [MulAction (GL (Fin a) F) Z] (φ : Z → GL (Fin a) F ⧸ ParahoricUnitGroup w b)
    (hφ : ∀ (g : GL (Fin a) F) z, φ (g • z) = g • φ z) (hIP : Iw' (w := w) a ≤ ParahoricUnitGroup w b) (s s0 : Finset Z)
    (hs : ∀ u : GL (Fin a) F, u ∈ Iw' (w := w) a → ∀ z ∈ s, u • z ∈ s) (hs0 : s0 ⊆ s)
    (h0 : ∀ z ∈ s0, ∃ n : GL (Fin a) F, IsMonomialMatrix₃ n ∧ φ z = n)
    (hfix : ∀ z ∈ s0, ∀ t : Fin a → U1 w, dT w t • z = z)
    (hdiv : ∀ z ∈ s, z ∉ s0 → dq w ∣ ((stabilizer (GL (Fin a) F) z).comap (dT w)).index)
    (A : Type) [CommRing A] (hq : (dq w : A) = 0) {M : Type} [AddCommGroup M] [Module A M]
    (f : GL (Fin a) F ⧸ ParahoricUnitGroup w b → M) :
    ∑ z ∈ s, f (φ z) = ∑ z ∈ s0, ∑ x ∈ (s.image φ).filter (· ∈ iwahoriOrbit₂ w (φ z)), f x := by
  rw [Finset.sum_comp]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul A, ← Nat.cast_smul_eq_nsmul A,
    count φ hφ hIP s s0 hs hs0 h0 hfix hdiv A hq x]
  congr 3
  exact Finset.filter_congr fun z _ => mem_iwahoriOrbit_symm

theorem perm_exists (B S S' : Finset (Fin a)) (hS : S ⊆ B) (hS' : S' ⊆ B) (hc : S.card = S'.card) :
    ∃ σ : Equiv.Perm (Fin a), (∀ i, σ i ∈ B ↔ i ∈ B) ∧ ∀ i, σ i ∈ S' ↔ i ∈ S := by
  let e1 : {x : {x // x ∈ B} // x.1 ∈ S} ≃ {x : {x // x ∈ B} // x.1 ∈ S'} :=
    (Equiv.subtypeSubtypeEquivSubtype fun h => hS h).trans
      ((Fintype.equivOfCardEq (by simp [hc])).trans
        (Equiv.subtypeSubtypeEquivSubtype fun h => hS' h).symm)
  let σ1 : Equiv.Perm {x // x ∈ B} := e1.extendSubtype
  refine ⟨Equiv.Perm.ofSubtype σ1, fun i => ?_, fun i => ?_⟩
  · by_cases hi : i ∈ B
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]; simp [hi]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
  · by_cases hi : i ∈ B
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
      by_cases h : i ∈ S
      · simp only [h, iff_true]; exact Equiv.extendSubtype_mem e1 ⟨i, hi⟩ h
      · simp only [h, iff_false]; exact Equiv.extendSubtype_not_mem e1 ⟨i, hi⟩ h
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
      exact ⟨fun h => absurd (hS' h) hi, fun h => absurd (hS h) hi⟩
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
