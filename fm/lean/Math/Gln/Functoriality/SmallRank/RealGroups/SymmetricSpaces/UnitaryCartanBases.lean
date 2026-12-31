import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Basic
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
structure FlaggedIndexPair (R : Fin N → Fin N → Prop) where
  a : Fin N
  b : Fin N
  im : Bool
  h : R a b
variable (R : Fin N → Fin N → Prop) [DecidableRel R]
def eIx : FlaggedIndexPair R ≃ {t : (Fin N × Fin N) × Bool // R t.1.1 t.1.2} where
  toFun i := ⟨((i.a, i.b), i.im), i.h⟩
  invFun t := ⟨t.1.1.1, t.1.1.2, t.1.2, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (FlaggedIndexPair R) := Fintype.ofEquiv _ (eIx R).symm
instance : LinearOrder (FlaggedIndexPair R) := LinearOrder.lift' (fun i => toLex (i.a, toLex (i.b, i.im))) (by
  rintro ⟨a, b, m, h⟩ ⟨a', b', m', h'⟩ e
  simp only [toLex_inj, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e; rfl)
theorem sum_flaggedIndexPair {M : Type} [AddCommMonoid M] (f : Fin N → Fin N → Bool → M) :
    ∑ i : FlaggedIndexPair R, f i.a i.b i.im = ∑ a, ∑ b, ∑ m, if R a b then f a b m else 0 := by
  rw [← (eIx R).symm.sum_comp]
  let g : (Fin N × Fin N) × Bool → M := fun t => f t.1.1 t.1.2 t.2
  show ∑ t : {t : (Fin N × Fin N) × Bool // R t.1.1 t.1.2}, g t.1 = _
  rw [← Finset.sum_subtype (Finset.univ.filter fun t : (Fin N × Fin N) × Bool => R t.1.1 t.1.2)
    (by simp) g, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
abbrev NoncompactBasisIndex := FlaggedIndexPair fun a b => sg a = 1 ∧ sg b = -1
def wv (m : Bool) : ℂ := if m then Complex.I else 1
def yv (a b : Fin N) (m : Bool) : Matrix (Fin N) (Fin N) ℂ := single a b (wv m) + (single a b (wv m))ᴴ
def cv (a b : Fin N) (m : Bool) (Z : Matrix (Fin N) (Fin N) ℂ) : ℝ := (Z a b * star (wv m)).re
def Sg : Matrix (Fin N) (Fin N) ℂ := diagonal fun a => ((sg a : ℤ) : ℂ)
def InP (Z : Matrix (Fin N) (Fin N) ℂ) : Prop := Zᴴ = Z ∧ Z * Sg sg = -(Sg sg * Z)
theorem un (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u
theorem InP.ent {Z : Matrix (Fin N) (Fin N) ℂ} (h : InP sg Z) {c d : Fin N} (e : sg c = sg d) : Z c d = 0 := by
  have := congrFun (congrFun h.2 c) d
  simp [Sg, e] at this
  rcases un (sg d) with h | h <;> simp [h] at this <;> first | linear_combination this / 2 | linear_combination -this / 2
theorem sum_bool_ite_zero {M : Type} [AddCommMonoid M] (p : Prop) [Decidable p] (f : Bool → M) :
    ∑ m, (if p then f m else 0) = if p then ∑ m, f m else 0 := by split_ifs <;> simp
theorem ite_add_zero_eq_add {M : Type} [AddMonoid M] (p : Prop) [Decidable p] (a b : M) :
    (if p then a + b else 0) = (if p then a else 0) + if p then b else 0 := by split_ifs <;> simp
theorem sA (P : Fin N → Fin N → Prop) [DecidableRel P] (f : Fin N → Fin N → ℂ) (c d : Fin N) :
    (∑ x, ∑ b, if P x b then single x b (f x b) else 0) c d = if P c d then f c d else 0 := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single c, Finset.sum_eq_single d]
  · by_cases h1 : P c d <;> simp [h1, single_apply]
  · intro b _ hb; split_ifs <;> simp [single_apply, hb]
  · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro b _; split_ifs <;> simp [single_apply, hx]
  · simp
theorem sB (P : Fin N → Fin N → Prop) [DecidableRel P] (f : Fin N → Fin N → ℂ) (c d : Fin N) :
    (∑ x, ∑ b, if P x b then single b x (f x b) else 0) c d = if P d c then f d c else 0 := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single d, Finset.sum_eq_single c]
  · by_cases h1 : P d c <;> simp [h1, single_apply]
  · intro b _ hb; split_ifs <;> simp [single_apply, hb]
  · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro b _; split_ifs <;> simp [single_apply, hx]
  · simp
theorem sum_m (a b : Fin N) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ∑ m, cv a b m Z • yv a b m = single a b (Z a b) + single b a (star (Z a b)) := by
  have e : ∀ z : ℂ, ((z.re : ℂ) + (z * -Complex.I).re * Complex.I) = z := fun z => Complex.ext (by simp) (by simp)
  ext c d
  simp only [Fintype.sum_bool, cv, yv, wv, if_true, Bool.false_eq_true, if_false, Matrix.add_apply, Matrix.smul_apply,
    single_apply, conjTranspose_apply]
  simp only [show (b = c ∧ a = d) ↔ (a = d ∧ b = c) from and_comm]
  split_ifs <;> apply Complex.ext <;> simp
theorem eq_sum_noncompact_elementary_basis {Z : Matrix (Fin N) (Fin N) ℂ} (h : InP sg Z) :
    Z = ∑ i : NoncompactBasisIndex sg, cv i.a i.b i.im Z • yv i.a i.b i.im := by
  rw [sum_flaggedIndexPair _ (fun a b m => cv a b m Z • yv a b m)]
  simp only [sum_bool_ite_zero, sum_m]
  ext c d
  simp only [ite_add_zero_eq_add, Finset.sum_add_distrib, Matrix.add_apply]
  rw [sA (fun x b => sg x = 1 ∧ sg b = -1) (fun x b => Z x b), sB (fun x b => sg x = 1 ∧ sg b = -1) (fun x b => star (Z x b))]
  rcases un (sg c) with hc | hc <;> rcases un (sg d) with hd | hd <;> simp [hc, hd]
  all_goals first | exact h.ent sg (hc.trans hd.symm) | (conv_lhs => rw [← h.1]); simp
def InCompactSubalgebra (Z : Matrix (Fin N) (Fin N) ℂ) : Prop := Zᴴ = -Z ∧ Z * Sg sg = Sg sg * Z
theorem InCompactSubalgebra.ent {Z : Matrix (Fin N) (Fin N) ℂ} (h : InCompactSubalgebra sg Z) {c d : Fin N} (e : sg c ≠ sg d) : Z c d = 0 := by
  have := congrFun (congrFun h.2 c) d
  simp [Sg] at this
  rcases un (sg c) with hc | hc <;> rcases un (sg d) with hd | hd
  all_goals first | exact absurd (hc.trans hd.symm) e | (simp [hc, hd] at this; first | linear_combination this / 2 | linear_combination -this / 2)
theorem InCompactSubalgebra.sk {Z : Matrix (Fin N) (Fin N) ℂ} (h : InCompactSubalgebra sg Z) (c d : Fin N) : Z c d = -star (Z d c) := by
  have := congrFun (congrFun h.1 c) d
  simp only [conjTranspose_apply, Matrix.neg_apply] at this; rw [this]; simp
abbrev IK := FlaggedIndexPair (fun a b => a < b ∧ sg a = sg b) ⊕ Fin N
def pa : IK sg → Fin N := Sum.elim (fun j => j.a) id
def pb : IK sg → Fin N := Sum.elim (fun j => j.b) id
def wk : IK sg → ℂ := Sum.elim (fun j => wv j.im) fun _ => Complex.I / Real.sqrt 2
def xv (a b : Fin N) (w : ℂ) : Matrix (Fin N) (Fin N) ℂ := single a b w - (single a b w)ᴴ
def skewBasisCoordinate (a b : Fin N) (w : ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) : ℝ := (Z a b * star w).re
theorem sum_skewBasisCoordinate_smul (a b : Fin N) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ∑ m, skewBasisCoordinate a b (wv m) Z • xv a b (wv m) = single a b (Z a b) + single b a (-star (Z a b)) := by
  ext c d
  simp only [Fintype.sum_bool, skewBasisCoordinate, xv, wv, if_true, Bool.false_eq_true, if_false, Matrix.add_apply, Matrix.smul_apply,
    single_apply, conjTranspose_apply, Matrix.sub_apply]
  simp only [show (b = c ∧ a = d) ↔ (a = d ∧ b = c) from and_comm]
  split_ifs <;> apply Complex.ext <;> simp
theorem diag_term (a : Fin N) (Z : Matrix (Fin N) (Fin N) ℂ) :
    skewBasisCoordinate a a (Complex.I / Real.sqrt 2) Z • xv a a (Complex.I / Real.sqrt 2) = single a a (Complex.I * (Z a a).im) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  have h3 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by rw [← Complex.ofReal_mul]; simp
  ext c d
  simp only [skewBasisCoordinate, xv, Matrix.smul_apply, single_apply, conjTranspose_apply, Matrix.sub_apply]
  simp only [show (a = d ∧ a = c) ↔ (a = c ∧ a = d) from and_comm]
  have h4 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq, h3]
  split_ifs <;> simp
  field_simp; rw [h4]; ring
theorem eq_sum_skewBasisCoordinate_of_compact {Z : Matrix (Fin N) (Fin N) ℂ} (h : InCompactSubalgebra sg Z) :
    Z = ∑ j : IK sg, skewBasisCoordinate (pa sg j) (pb sg j) (wk sg j) Z • xv (pa sg j) (pb sg j) (wk sg j) := by
  rw [Fintype.sum_sum_type]
  simp only [pa, pb, wk, Sum.elim_inl, Sum.elim_inr, id, diag_term]
  rw [sum_flaggedIndexPair _ (fun a b m => skewBasisCoordinate a b (wv m) Z • xv a b (wv m))]
  simp only [sum_bool_ite_zero, sum_skewBasisCoordinate_smul]
  ext c d
  simp only [ite_add_zero_eq_add, Finset.sum_add_distrib, Matrix.add_apply]
  rw [sA (fun x b => x < b ∧ sg x = sg b) (fun x b => Z x b), sB (fun x b => x < b ∧ sg x = sg b) (fun x b => -star (Z x b))]
  rw [Matrix.sum_apply, Finset.sum_eq_single c (fun b _ hb => by simp [single_apply, hb]) (by simp)]
  rcases lt_trichotomy c d with hl | rfl | hl
  · have : ¬ d < c := not_lt.2 hl.le
    by_cases e : sg c = sg d
    · simp [hl, this, e, single_apply, hl.ne]
    · simp [hl, this, e, single_apply, hl.ne, h.ent sg e]
  · have := h.sk sg c c
    have h0 : (Z c c).re = 0 := by
      have := congrArg Complex.re this; simp at this; linarith
    simp [single_apply]; apply Complex.ext <;> simp [h0]
  · have : ¬ c < d := not_lt.2 hl.le
    by_cases e : sg d = sg c
    · simp [hl, this, e, single_apply, hl.ne']; exact h.sk sg c d
    · simp [hl, this, e, single_apply, hl.ne', h.ent sg (Ne.symm e)]
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
abbrev ComplexFinMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
def ip (Z W : ComplexFinMatrix N) : ℝ := (Z * W).trace.re / 2
theorem traceForm_add_right₂ (Z W W' : ComplexFinMatrix N) : ip Z (W + W') = ip Z W + ip Z W' := by
  simp [ip, Matrix.mul_add, trace_add]; ring
theorem traceForm_smul_right₂ (Z W : ComplexFinMatrix N) (r : ℝ) : ip Z (r • W) = r * ip Z W := by
  simp [ip, Matrix.mul_smul, trace_smul]; ring
theorem traceForm_sum_right {α : Type} (s : Finset α) (Z : ComplexFinMatrix N) (f : α → ComplexFinMatrix N) : ip Z (∑ a ∈ s, f a) = ∑ a ∈ s, ip Z (f a) := by
  simp [ip, Matrix.mul_sum, trace_sum, Finset.sum_div]
theorem traceForm_comm₃ (Z W : ComplexFinMatrix N) : ip Z W = ip W Z := by simp only [ip]; rw [trace_mul_comm]
theorem traceForm_unitary_conj {k : ComplexFinMatrix N} (hk : kᴴ * k = 1) (Z W : ComplexFinMatrix N) : ip (k * Z * kᴴ) (k * W * kᴴ) = ip Z W := by
  simp only [ip]
  rw [show k * Z * kᴴ * (k * W * kᴴ) = k * (Z * W * kᴴ) by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc kᴴ k, hk, Matrix.one_mul],
    trace_mul_comm, Matrix.mul_assoc, hk, Matrix.mul_one]
theorem tr3 (P Q R : ComplexFinMatrix N) : (P * Q * R).trace = (Q * R * P).trace := by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
theorem ip_commutator_antisymm (X A B : ComplexFinMatrix N) : ip (X * A - A * X) B = -ip (X * B - B * X) A := by
  have r1 := tr3 A X B; have r2 := (tr3 B X A).symm
  simp only [ip, Matrix.sub_mul, trace_sub, Complex.sub_re, r1, r2]; ring
theorem ip_commutator_cyclic (X A B : ComplexFinMatrix N) : ip (X * A - A * X) B = ip (A * B - B * A) X := by
  have r1 := tr3 X A B; have r2 := (tr3 B A X).symm
  simp only [ip, Matrix.sub_mul, trace_sub, Complex.sub_re, r1, r2]
theorem tr_single (Z : ComplexFinMatrix N) (a b : Fin N) (w : ℂ) : (Z * single a b w).trace = Z b a * w := by
  simp [trace, Matrix.mul_apply, single_apply, ite_and, Finset.sum_ite_eq]
theorem cv_eq_ip_yv_of_hermitian {Z : ComplexFinMatrix N} (h : Zᴴ = Z) (a b : Fin N) (m : Bool) : cv a b m Z = ip Z (yv a b m) := by
  have e : Z b a = star (Z a b) := by have := congrFun (congrFun h b) a; simp at this; exact this.symm
  simp only [cv, ip, yv, Matrix.mul_add, trace_add, conjTranspose_single, tr_single, e]
  simp [Complex.mul_re]
theorem coordinate_eq_neg_ip_xv_of_skew {Z : ComplexFinMatrix N} (h : Zᴴ = -Z) (a b : Fin N) (w : ℂ) : skewBasisCoordinate a b w Z = -ip Z (xv a b w) := by
  have e : Z b a = -star (Z a b) := by
    have := congrFun (congrFun h b) a; simp at this; simp [this]
  simp only [skewBasisCoordinate, ip, xv, Matrix.mul_sub, trace_sub, conjTranspose_single, tr_single, e]
  simp [Complex.mul_re]; ring
theorem FlaggedIndexPair.eq_iff {R : Fin N → Fin N → Prop} (i i' : FlaggedIndexPair R) : i = i' ↔ i.a = i'.a ∧ i.b = i'.b ∧ i.im = i'.im := by
  constructor
  · rintro rfl; simp
  · obtain ⟨a, b, m, h⟩ := i; obtain ⟨a', b', m', h'⟩ := i'; rintro ⟨rfl, rfl, rfl⟩; rfl
def Y (i : NoncompactBasisIndex sg) : ComplexFinMatrix N := yv i.a i.b i.im
def X (j : IK sg) : ComplexFinMatrix N := xv (pa sg j) (pb sg j) (wk sg j)
def cp (i : NoncompactBasisIndex sg) (Z : ComplexFinMatrix N) : ℝ := cv i.a i.b i.im Z
def ck (j : IK sg) (Z : ComplexFinMatrix N) : ℝ := skewBasisCoordinate (pa sg j) (pb sg j) (wk sg j) Z
theorem sd (a b : Fin N) (w : ℂ) (s : Fin N → ℂ) : single a b w * diagonal s = single a b (w * s b) := by
  ext c d; simp only [mul_diagonal, single_apply]; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp
theorem ds (a b : Fin N) (w : ℂ) (s : Fin N → ℂ) : diagonal s * single a b w = single a b (s a * w) := by
  ext c d; simp only [diagonal_mul, single_apply]; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp
theorem single_neg' (a b : Fin N) (w : ℂ) : single a b (-w) = -single a b w := by
  ext c d; simp only [single_apply, Matrix.neg_apply]; split_ifs <;> simp
theorem noncompactBasis_mem (i : NoncompactBasisIndex sg) : InP sg (Y sg i) := by
  obtain ⟨a, b, m, ha, hb⟩ := i
  refine ⟨by simp [Y, yv, add_comm], ?_⟩
  simp only [Y, yv, Sg, conjTranspose_single, Matrix.add_mul, Matrix.mul_add, sd, ds, ha, hb]
  simp [single_neg']; abel
theorem compactBasis_inCompactSubalgebra (j : IK sg) : InCompactSubalgebra sg (X sg j) := by
  refine ⟨by simp [X, xv], ?_⟩
  have e : sg (pa sg j) = sg (pb sg j) := by cases j with
    | inl j => exact j.h.2
    | inr a => rfl
  simp only [X, xv, Sg, conjTranspose_single, Matrix.sub_mul, Matrix.mul_sub, sd, ds, e, mul_comm]
theorem units_int_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by decide
theorem noncompactCoordinate_basis (i i' : NoncompactBasisIndex sg) : cp sg i' (Y sg i) = if i = i' then 1 else 0 := by
  obtain ⟨a, b, m, ha, hb⟩ := i; obtain ⟨a', b', m', ha', hb'⟩ := i'
  simp only [cp, cv, Y, yv, Matrix.add_apply, conjTranspose_apply, single_apply]
  have hx : ¬ (a = b' ∧ b = a') := by rintro ⟨rfl, rfl⟩; rw [ha] at hb'; exact units_int_one_ne_neg_one hb'
  have hy : ¬ (a' = b' ∧ b' = a') := fun h => by rw [h.1, hb'] at ha'; exact units_int_one_ne_neg_one ha'.symm
  by_cases h : a = a' ∧ b = b' <;> cases m <;> cases m' <;> simp [h, hx, hy, wv, FlaggedIndexPair.eq_iff]
theorem ck_X_eq_ite (j j' : IK sg) : ck sg j' (X sg j) = if j = j' then 1 else 0 := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  have h3 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow]; simp
  rcases j with ⟨a, b, m, hab, e⟩ | a <;> rcases j' with ⟨a', b', m', hab', e'⟩ | a'
  · simp only [ck, skewBasisCoordinate, X, xv, pa, pb, wk, Sum.elim_inl, Sum.inl.injEq, FlaggedIndexPair.eq_iff, Matrix.sub_apply,
      conjTranspose_apply, single_apply]
    have hx : ¬ (a = b' ∧ b = a') := by rintro ⟨rfl, rfl⟩; exact lt_asymm hab hab'
    have hy : ¬ (a' = b' ∧ b' = a') := fun h => hab'.ne h.1
    by_cases h : a = a' ∧ b = b' <;> cases m <;> cases m' <;> simp [h, hx, hy, wv]
  · simp only [ck, skewBasisCoordinate, X, xv, pa, pb, wk, Sum.elim_inl, Sum.elim_inr, id, reduceCtorEq, if_false, Matrix.sub_apply,
      conjTranspose_apply, single_apply]
    have : ¬ (a = a' ∧ b = a') := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
    have : ¬ (b = a' ∧ a = a') := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
    simp [*]
  · simp only [ck, skewBasisCoordinate, X, xv, pa, pb, wk, Sum.elim_inl, Sum.elim_inr, id, reduceCtorEq, if_false, Matrix.sub_apply,
      conjTranspose_apply, single_apply]
    have : ¬ (a = a' ∧ a = b') := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab'
    have : ¬ (a = b' ∧ a = a') := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab'
    simp [*]
  · simp only [ck, skewBasisCoordinate, X, xv, pa, pb, wk, Sum.elim_inr, id, Sum.inr.injEq, Matrix.sub_apply,
      conjTranspose_apply, single_apply, and_self]
    by_cases h : a = a' <;> simp [h]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
theorem eq_sum_noncompactBasis {Z : ComplexFinMatrix N} (h : InP sg Z) : Z = ∑ i, cp sg i Z • Y sg i := eq_sum_noncompact_elementary_basis sg h
theorem eq_sum_compactBasis {Z : ComplexFinMatrix N} (h : InCompactSubalgebra sg Z) : Z = ∑ j, ck sg j Z • X sg j := eq_sum_skewBasisCoordinate_of_compact sg h
theorem cp_eq_ip_Y {Z : ComplexFinMatrix N} (h : InP sg Z) (i : NoncompactBasisIndex sg) : cp sg i Z = ip Z (Y sg i) := cv_eq_ip_yv_of_hermitian h.1 _ _ _
theorem ck_eq_neg_ip_X {Z : ComplexFinMatrix N} (h : InCompactSubalgebra sg Z) (j : IK sg) : ck sg j Z = -ip Z (X sg j) := coordinate_eq_neg_ip_xv_of_skew h.1 _ _ _
theorem parseval_noncompact {Z W : ComplexFinMatrix N} (hZ : InP sg Z) (hW : InP sg W) : ip Z W = ∑ i, cp sg i Z * cp sg i W := by
  conv_lhs => rw [eq_sum_noncompactBasis sg hW]
  rw [traceForm_sum_right]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [traceForm_smul_right₂, cp_eq_ip_Y sg hZ, mul_comm]
theorem parseval_inCompactSubalgebra {Z W : ComplexFinMatrix N} (hZ : InCompactSubalgebra sg Z) (hW : InCompactSubalgebra sg W) : ip Z W = -∑ j, ck sg j Z * ck sg j W := by
  conv_lhs => rw [eq_sum_compactBasis sg hW]
  rw [traceForm_sum_right, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [traceForm_smul_right₂, ck_eq_neg_ip_X sg hZ]; ring
theorem conjTranspose_Sg : (Sg sg)ᴴ = Sg sg := by simp [Sg, diagonal_conjTranspose]
theorem commutator_inP_of_inK_of_inP {A B : ComplexFinMatrix N} (hA : InCompactSubalgebra sg A) (hB : InP sg B) : InP sg (A * B - B * A) := by
  refine ⟨by rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.1, hB.1]; noncomm_ring, ?_⟩
  have h1 : A * B * Sg sg = -(Sg sg * (A * B)) := by
    rw [Matrix.mul_assoc, hB.2, Matrix.mul_neg, ← Matrix.mul_assoc, hA.2, Matrix.mul_assoc]
  have h2 : B * A * Sg sg = -(Sg sg * (B * A)) := by
    rw [Matrix.mul_assoc, hA.2, ← Matrix.mul_assoc, hB.2, Matrix.neg_mul, Matrix.mul_assoc]
  rw [Matrix.sub_mul, h1, h2, Matrix.mul_sub]; abel
theorem commutator_inK_of_inP_of_inP {A B : ComplexFinMatrix N} (hA : InP sg A) (hB : InP sg B) : InCompactSubalgebra sg (A * B - B * A) := by
  refine ⟨by simp [conjTranspose_sub, conjTranspose_mul, hA.1, hB.1], ?_⟩
  have h1 : A * B * Sg sg = Sg sg * (A * B) := by
    rw [Matrix.mul_assoc, hB.2, Matrix.mul_neg, ← Matrix.mul_assoc, hA.2, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have h2 : B * A * Sg sg = Sg sg * (B * A) := by
    rw [Matrix.mul_assoc, hA.2, Matrix.mul_neg, ← Matrix.mul_assoc, hB.2, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [Matrix.sub_mul, h1, h2, Matrix.mul_sub]
theorem kS {k : ComplexFinMatrix N} (hk : kᴴ * k = 1) (hS : k * Sg sg * kᴴ = Sg sg) : k * Sg sg = Sg sg * k := by
  conv_rhs => rw [← hS]
  rw [Matrix.mul_assoc _ kᴴ, hk, Matrix.mul_one]
theorem kS' {k : ComplexFinMatrix N} (h : k * Sg sg = Sg sg * k) : kᴴ * Sg sg = Sg sg * kᴴ := by
  have := congrArg conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_Sg] at this; exact this.symm
theorem noncompact_conj_mem {k : ComplexFinMatrix N} (hS : k * Sg sg = Sg sg * k) {Z : ComplexFinMatrix N} (hZ : InP sg Z) : InP sg (k * Z * kᴴ) := by
  refine ⟨by simp [conjTranspose_mul, hZ.1, Matrix.mul_assoc], ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, kS' sg hS, ← Matrix.mul_assoc Z, hZ.2]
  simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hS]
theorem inCompactSubalgebra_conj {k : ComplexFinMatrix N} (hS : k * Sg sg = Sg sg * k) {Z : ComplexFinMatrix N} (hZ : InCompactSubalgebra sg Z) : InCompactSubalgebra sg (k * Z * kᴴ) := by
  refine ⟨by simp [conjTranspose_mul, hZ.1, Matrix.mul_assoc], ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, kS' sg hS, ← Matrix.mul_assoc Z, hZ.2]
  simp only [← Matrix.mul_assoc, hS]
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
theorem Sg_mul_self₂ : Sg sg * Sg sg = 1 := by
  rw [Sg, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
  rcases un (sg a) with h | h <;> simp [h]
theorem hS : IsHermitianInvolution (Sg sg) := ⟨conjTranspose_Sg sg, Sg_mul_self₂ sg⟩
theorem InP.inG {Z : ComplexFinMatrix N} (h : InP sg Z) : InUnitaryLieAlgebra (Sg sg) Z := by
  rw [InUnitaryLieAlgebra, h.1, h.2, neg_add_cancel]
theorem InCompactSubalgebra.inG {Z : ComplexFinMatrix N} (h : InCompactSubalgebra sg Z) : InUnitaryLieAlgebra (Sg sg) Z := by
  rw [InUnitaryLieAlgebra, h.1, h.2, Matrix.mul_neg, add_neg_cancel]
theorem conjTranspose_eq_neg_sign_conj {Z : ComplexFinMatrix N} (h : InUnitaryLieAlgebra (Sg sg) Z) : Zᴴ = -(Sg sg * Z * Sg sg) := by
  have : Sg sg * (Z * Sg sg + Sg sg * Zᴴ) = 0 := by rw [h, Matrix.mul_zero]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Sg_mul_self₂, Matrix.one_mul] at this
  exact eq_neg_of_add_eq_zero_right this
theorem dec_p {Z : ComplexFinMatrix N} (h : InUnitaryLieAlgebra (Sg sg) Z) : InP sg ((1 / 2 : ℝ) • (Z + Zᴴ)) := by
  have e := conjTranspose_eq_neg_sign_conj sg h
  have h1 : Zᴴ * Sg sg = -(Sg sg * Z) := by rw [e, Matrix.neg_mul, Matrix.mul_assoc, Sg_mul_self₂, Matrix.mul_one]
  have h2 : Z * Sg sg = -(Sg sg * Zᴴ) := eq_neg_of_add_eq_zero_left h
  refine ⟨by simp [add_comm], ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, h1, h2, Matrix.mul_add]; module
theorem dec_k {Z : ComplexFinMatrix N} (h : InUnitaryLieAlgebra (Sg sg) Z) : InCompactSubalgebra sg ((1 / 2 : ℝ) • (Z - Zᴴ)) := by
  have e := conjTranspose_eq_neg_sign_conj sg h
  have h1 : Zᴴ * Sg sg = -(Sg sg * Z) := by rw [e, Matrix.neg_mul, Matrix.mul_assoc, Sg_mul_self₂, Matrix.mul_one]
  have h2 : Z * Sg sg = -(Sg sg * Zᴴ) := eq_neg_of_add_eq_zero_left h
  refine ⟨by simp [conjTranspose_sub, smul_sub], ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, h1, h2, Matrix.mul_sub]; module
theorem dec {Z : ComplexFinMatrix N} : Z = (1 / 2 : ℝ) • (Z + Zᴴ) + (1 / 2 : ℝ) • (Z - Zᴴ) := by
  rw [← smul_add]; module
def gU : Submodule ℝ (ComplexFinMatrix N) where
  carrier := {X | InUnitaryLieAlgebra (Sg sg) X}
  add_mem' {X Y} hX hY := by
    show (X + Y) * _ + _ * (X + Y)ᴴ = 0
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    have : X * Sg sg + Sg sg * Xᴴ = 0 := hX
    have : Y * Sg sg + Sg sg * Yᴴ = 0 := hY
    rw [show X * Sg sg + Y * Sg sg + (Sg sg * Xᴴ + Sg sg * Yᴴ) = (X * Sg sg + Sg sg * Xᴴ) + (Y * Sg sg + Sg sg * Yᴴ) by abel]
    simp [*]
  zero_mem' := by show (0 : ComplexFinMatrix N) * _ + _ * (0 : ComplexFinMatrix N)ᴴ = 0; simp
  smul_mem' r X hX := by
    show (r • X) * _ + _ * (r • X)ᴴ = 0
    have : X * Sg sg + Sg sg * Xᴴ = 0 := hX
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, this, smul_zero]
theorem exp_mem {X : ComplexFinMatrix N} (hX : InUnitaryLieAlgebra (Sg sg) X) (t : ℝ) :
    NormedSpace.exp (t • X) * Sg sg * (NormedSpace.exp (t • X))ᴴ = Sg sg := by
  have h := exists_isOneParameterSubgroup (hS sg) hX
  obtain ⟨γ, hγ⟩ := h
  have := mat_mem (γ t); rwa [hγ t] at this
def exU (X : gU sg) (t : ℝ) : UC (Sg sg) := mkU (hS sg) (NormedSpace.exp (t • X.1)) (exp_mem sg X.2 t)
theorem mat_exU (X : gU sg) (t : ℝ) : mat (exU sg X t) = NormedSpace.exp (t • X.1) := rfl
theorem ad_mem (x : UC (Sg sg)) {X : ComplexFinMatrix N} (hX : InUnitaryLieAlgebra (Sg sg) X) : InUnitaryLieAlgebra (Sg sg) (mat x⁻¹ * X * mat x) := by
  have e1 : mat x * Sg sg = Sg sg * (mat x⁻¹)ᴴ := by
    calc mat x * Sg sg = mat x * (mat x⁻¹ * Sg sg * (mat x⁻¹)ᴴ) := by rw [mat_mem]
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mat_mul_inv, Matrix.one_mul]
  have e2 : Sg sg * (mat x)ᴴ = mat x⁻¹ * Sg sg := by
    calc Sg sg * (mat x)ᴴ = mat x⁻¹ * (mat x * Sg sg * (mat x)ᴴ) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mat_inv_mul, Matrix.one_mul]
      _ = _ := by rw [mat_mem]
  have h : X * Sg sg + Sg sg * Xᴴ = 0 := hX
  show mat x⁻¹ * X * mat x * Sg sg + Sg sg * (mat x⁻¹ * X * mat x)ᴴ = 0
  have t1 : mat x⁻¹ * X * mat x * Sg sg = mat x⁻¹ * X * Sg sg * (mat x⁻¹)ᴴ := by
    rw [Matrix.mul_assoc (mat x⁻¹ * X), e1, ← Matrix.mul_assoc]
  have t2 : Sg sg * (mat x⁻¹ * X * mat x)ᴴ = mat x⁻¹ * Sg sg * Xᴴ * (mat x⁻¹)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc, e2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [t1, t2, show mat x⁻¹ * X * Sg sg * (mat x⁻¹)ᴴ + mat x⁻¹ * Sg sg * Xᴴ * (mat x⁻¹)ᴴ =
    mat x⁻¹ * (X * Sg sg + Sg sg * Xᴴ) * (mat x⁻¹)ᴴ by noncomm_ring, h]
  simp
def unitaryAdjointP (x : UC (Sg sg)) : Matrix (NoncompactBasisIndex sg) (NoncompactBasisIndex sg) ℝ := of fun i j => cp sg i (mat x * Y sg j * (mat x)ᴴ)
def unitaryAdjointK (x : UC (Sg sg)) : Matrix (IK sg) (IK sg) ℝ := of fun a b => ck sg a (mat x * X sg b * (mat x)ᴴ)
def cU (a : IK sg) : Matrix (NoncompactBasisIndex sg) (NoncompactBasisIndex sg) ℝ := of fun i j => cp sg i (X sg a * Y sg j - Y sg j * X sg a)
theorem conjTranspose_mul_self_of_mem_KC {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) : (mat k)ᴴ * mat k = 1 := mul_eq_one_comm.1 (mem_realUnitaryMaximalCompact.1 hk)
theorem commute_Sg_of_mem_KC {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) : mat k * Sg sg = Sg sg * mat k := kS sg (conjTranspose_mul_self_of_mem_KC sg hk) (mat_mem k)
theorem traceForm_neg_left (A B : ComplexFinMatrix N) : ip (-A) B = -ip A B := by simp [ip, Matrix.neg_mul, trace_neg]; ring
theorem mul_noncompactBasis_eq_unitaryAdjointP {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (j : NoncompactBasisIndex sg) :
    mat k * Y sg j = (∑ i, unitaryAdjointP sg k i j • Y sg i) * mat k := by
  have := eq_sum_noncompactBasis sg (noncompact_conj_mem sg (commute_Sg_of_mem_KC sg hk) (noncompactBasis_mem sg j))
  simp only [unitaryAdjointP, of_apply]; rw [← this, Matrix.mul_assoc, conjTranspose_mul_self_of_mem_KC sg hk, Matrix.mul_one]
theorem mul_compactBasis_eq_unitaryAdjointK {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (b : IK sg) :
    mat k * X sg b = (∑ a, unitaryAdjointK sg k a b • X sg a) * mat k := by
  have := eq_sum_compactBasis sg (inCompactSubalgebra_conj sg (commute_Sg_of_mem_KC sg hk) (compactBasis_inCompactSubalgebra sg b))
  simp only [unitaryAdjointK, of_apply]; rw [← this, Matrix.mul_assoc, conjTranspose_mul_self_of_mem_KC sg hk, Matrix.mul_one]
theorem adjointP_orthogonal {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) : (unitaryAdjointP sg k)ᵀ * unitaryAdjointP sg k = 1 := by
  ext j l
  simp only [Matrix.mul_apply, transpose_apply, unitaryAdjointP, of_apply]
  rw [← parseval_noncompact sg (noncompact_conj_mem sg (commute_Sg_of_mem_KC sg hk) (noncompactBasis_mem sg j)) (noncompact_conj_mem sg (commute_Sg_of_mem_KC sg hk) (noncompactBasis_mem sg l)), traceForm_unitary_conj (conjTranspose_mul_self_of_mem_KC sg hk),
    ← cp_eq_ip_Y sg (noncompactBasis_mem sg j), noncompactCoordinate_basis, one_apply]
theorem adjointK_orthogonal {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) : (unitaryAdjointK sg k)ᵀ * unitaryAdjointK sg k = 1 := by
  ext b c
  simp only [Matrix.mul_apply, transpose_apply, unitaryAdjointK, of_apply]
  rw [← neg_neg (∑ _ : IK sg, _), ← parseval_inCompactSubalgebra sg (inCompactSubalgebra_conj sg (commute_Sg_of_mem_KC sg hk) (compactBasis_inCompactSubalgebra sg b)) (inCompactSubalgebra_conj sg (commute_Sg_of_mem_KC sg hk) (compactBasis_inCompactSubalgebra sg c)),
    traceForm_unitary_conj (conjTranspose_mul_self_of_mem_KC sg hk), ← neg_neg (ip _ _), ← ck_eq_neg_ip_X sg (compactBasis_inCompactSubalgebra sg b), ck_X_eq_ite, one_apply, neg_neg]
theorem c_anti (a : IK sg) : (cU sg a)ᵀ = -cU sg a := by
  ext i j
  simp only [transpose_apply, cU, of_apply, Matrix.neg_apply]
  rw [cp_eq_ip_Y sg (commutator_inP_of_inK_of_inP sg (compactBasis_inCompactSubalgebra sg a) (noncompactBasis_mem sg i)), cp_eq_ip_Y sg (commutator_inP_of_inK_of_inP sg (compactBasis_inCompactSubalgebra sg a) (noncompactBasis_mem sg j)), ip_commutator_antisymm]
theorem bracket_compact_noncompact_basis (a : IK sg) (j : NoncompactBasisIndex sg) : X sg a * Y sg j - Y sg j * X sg a = ∑ i, cU sg a i j • Y sg i :=
  eq_sum_noncompactBasis sg (commutator_inP_of_inK_of_inP sg (compactBasis_inCompactSubalgebra sg a) (noncompactBasis_mem sg j))
theorem bracket_noncompact_noncompact_basis (i j : NoncompactBasisIndex sg) : Y sg i * Y sg j - Y sg j * Y sg i = ∑ a, cU sg a i j • X sg a := by
  conv_lhs => rw [eq_sum_compactBasis sg (commutator_inK_of_inP_of_inP sg (noncompactBasis_mem sg i) (noncompactBasis_mem sg j))]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [cU, of_apply]
  rw [ck_eq_neg_ip_X sg (commutator_inK_of_inP_of_inP sg (noncompactBasis_mem sg i) (noncompactBasis_mem sg j)), cp_eq_ip_Y sg (commutator_inP_of_inK_of_inP sg (compactBasis_inCompactSubalgebra sg a) (noncompactBasis_mem sg j)), ip_commutator_cyclic,
    ← neg_sub, traceForm_neg_left, neg_neg]
theorem exU_K (X : gU sg) (hX : InCompactSubalgebra sg X.1) (t : ℝ) : exU sg X t ∈ RealUnitaryMaximalCompact (Sg sg) := by
  rw [mem_realUnitaryMaximalCompact, mat_exU, ← Matrix.exp_conjTranspose, conjTranspose_smul, hX.1, star_trivial, smul_neg,
    ← Matrix.exp_add_of_commute (t • X.1) (-(t • X.1)) ((Commute.refl (t • X.1)).neg_right), add_neg_cancel,
    NormedSpace.exp_zero]
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ}
structure Prj (P Q : ComplexFinMatrix N) : Prop where
  pp : P * P = P
  qq : Q * Q = Q
  pq : P * Q = 0
  qp : Q * P = 0
  sum : P + Q = 1
  ph : Pᴴ = P
  qh : Qᴴ = Q
theorem blk {J : ComplexFinMatrix N} (hJ : J * J = J) (hJh : Jᴴ = J) {M : ComplexFinMatrix N} (h1 : J * M = M) (h2 : M * J = M) (h : M * Mᴴ = J) :
    Mᴴ * M = J := by
  have e1 : M * (1 - J) = 0 := by rw [Matrix.mul_sub, h2, Matrix.mul_one, sub_self]
  have e2 : (1 - J) * M = 0 := by rw [Matrix.sub_mul, h1, Matrix.one_mul, sub_self]
  have e3 : (1 - J)ᴴ = 1 - J := by rw [conjTranspose_sub, hJh, conjTranspose_one]
  have e4 : (1 - J) * (1 - J) = 1 - J := by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hJ]; simp
  have hA : (M + (1 - J)) * (M + (1 - J))ᴴ = 1 := by
    rw [conjTranspose_add, e3, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h, e1, e4,
      show (1 - J) * Mᴴ = (M * (1 - J))ᴴ by rw [conjTranspose_mul, e3], e1]; simp
  have hB := mul_eq_one_comm.1 hA
  rw [conjTranspose_add, e3, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e2, e4,
    show Mᴴ * (1 - J) = ((1 - J) * M)ᴴ by rw [conjTranspose_mul, e3], e2] at hB
  simp at hB
  rw [← sub_eq_zero]; rw [← sub_eq_zero] at hB; rw [← hB]; abel
variable {P Q : ComplexFinMatrix N} (h : Prj P Q)
include h
theorem Prj.pp' (M : ComplexFinMatrix N) : P * (P * M) = P * M := by rw [← Matrix.mul_assoc, h.pp]
theorem Prj.qq' (M : ComplexFinMatrix N) : Q * (Q * M) = Q * M := by rw [← Matrix.mul_assoc, h.qq]
theorem Prj.pq' (M : ComplexFinMatrix N) : P * (Q * M) = 0 := by rw [← Matrix.mul_assoc, h.pq, Matrix.zero_mul]
theorem Prj.qp' (M : ComplexFinMatrix N) : Q * (P * M) = 0 := by rw [← Matrix.mul_assoc, h.qp, Matrix.zero_mul]
theorem Prj.split (M : ComplexFinMatrix N) : M = P * M + Q * M := by rw [← Matrix.add_mul, h.sum, Matrix.one_mul]
def moebiusAction₂ (P Q x Z : ComplexFinMatrix N) : ComplexFinMatrix N := P * (x * (Z + Q)) * Q * (Q * (x * (Z + Q)) * Q + P)⁻¹
def dnm (P Q x Z : ComplexFinMatrix N) : ComplexFinMatrix N := Q * (x * (Z + Q)) * Q + P
theorem isUnit_of_isUnit_conjTranspose_mul_self {D : ComplexFinMatrix N} (h : IsUnit (Dᴴ * D)) : IsUnit D := by
  rw [isUnit_iff_isUnit_det, det_mul] at h
  exact (isUnit_iff_isUnit_det D).2 (isUnit_of_mul_isUnit_right h)
variable {x Z : ComplexFinMatrix N} (hx : xᴴ * (P - Q) * x = P - Q) (hZ : P * Z * Q = Z)
include hZ
theorem Prj.pz : P * Z = Z := calc
  P * Z = P * (P * Z * Q) := by rw [hZ]
  _ = P * Z * Q := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.pp]
  _ = Z := hZ
theorem Prj.zq : Z * Q = Z := calc
  Z * Q = P * Z * Q * Q := by rw [hZ]
  _ = P * Z * Q := by rw [Matrix.mul_assoc, h.qq]
  _ = Z := hZ
theorem Prj.left_mul_point_eq_zero : Q * Z = 0 := by rw [← hZ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.qp, Matrix.zero_mul, Matrix.zero_mul]
theorem Prj.zp : Z * P = 0 := by rw [← hZ, Matrix.mul_assoc, h.qp, Matrix.mul_zero]
theorem Prj.conjTranspose_mul_right_eq_zero : Zᴴ * Q = 0 := by rw [← h.qh, ← conjTranspose_mul, h.left_mul_point_eq_zero hZ, conjTranspose_zero]
theorem Prj.wq : x * (Z + Q) * Q = x * (Z + Q) := by rw [Matrix.mul_assoc, Matrix.add_mul, h.zq hZ, h.qq]
include hx
theorem Prj.key : (x * (Z + Q))ᴴ * (P - Q) * (x * (Z + Q)) = Zᴴ * Z - Q := by
  rw [conjTranspose_mul, show (Z + Q)ᴴ * xᴴ * (P - Q) * (x * (Z + Q)) = (Z + Q)ᴴ * (xᴴ * (P - Q) * x) * (Z + Q) by
    simp only [Matrix.mul_assoc], hx, conjTranspose_add, h.qh]
  have e : (P - Q) * (Z + Q) = Z - Q := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, h.pz hZ, h.pq, h.left_mul_point_eq_zero hZ, h.qq]; abel
  rw [Matrix.mul_assoc, e, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, h.conjTranspose_mul_right_eq_zero hZ, h.left_mul_point_eq_zero hZ, h.qq]; abel
theorem Prj.dd : (dnm P Q x Z)ᴴ * dnm P Q x Z = (1 - Zᴴ * Z) + (P * (x * (Z + Q)) * Q)ᴴ * (P * (x * (Z + Q)) * Q) := by
  have hw := h.wq (x := x) hZ; have k := h.key hx hZ
  unfold dnm
  generalize x * (Z + Q) = W at hw k ⊢
  rw [Matrix.mul_assoc Q W Q, hw, Matrix.mul_assoc P W Q, hw, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    h.qh, h.ph]
  have k' : Wᴴ * Q * W = Wᴴ * P * W - (Zᴴ * Z - Q) := by rw [← k, Matrix.mul_sub, Matrix.sub_mul]; abel
  have e1 : Wᴴ * Q * (Q * W) = Wᴴ * Q * W := by rw [← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ, h.qq]
  have e2 : Wᴴ * Q * P = 0 := by rw [Matrix.mul_assoc, h.qp, Matrix.mul_zero]
  have e3 : Wᴴ * P * (P * W) = Wᴴ * P * W := by rw [← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ, h.pp]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1, e2, h.pq', h.pp, e3, k', ← h.sum]; abel
variable (hpd : (1 - Zᴴ * Z).PosDef)
include hpd
theorem Prj.unit : IsUnit (dnm P Q x Z) :=
  isUnit_of_isUnit_conjTranspose_mul_self h (by rw [h.dd hx hZ]; exact (hpd.add_posSemidef (posSemidef_conjTranspose_mul_self _)).isUnit)
theorem Prj.dq : dnm P Q x Z * Q = Q * dnm P Q x Z := by
  simp only [dnm, Matrix.add_mul, Matrix.mul_add, h.pq, Matrix.mul_assoc, h.qq, h.qp, h.qq']
theorem Prj.denominator_inv_commute_proj : (dnm P Q x Z)⁻¹ * Q = Q * (dnm P Q x Z)⁻¹ := by
  have u := (isUnit_iff_isUnit_det _).1 (h.unit hx hZ hpd)
  calc (dnm P Q x Z)⁻¹ * Q = (dnm P Q x Z)⁻¹ * (Q * dnm P Q x Z) * (dnm P Q x Z)⁻¹ := by
        symm; rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
    _ = _ := by rw [← h.dq hx hZ hpd, ← Matrix.mul_assoc (dnm P Q x Z)⁻¹, nonsing_inv_mul _ u, Matrix.one_mul]
theorem Prj.mul_moebiusAction_mul_eq_self : P * moebiusAction₂ P Q x Z * Q = moebiusAction₂ P Q x Z := by
  have e : moebiusAction₂ P Q x Z = P * (x * (Z + Q)) * Q * (dnm P Q x Z)⁻¹ := rfl
  rw [e, show P * (P * (x * (Z + Q)) * Q * (dnm P Q x Z)⁻¹) * Q =
    P * P * (x * (Z + Q)) * (Q * ((dnm P Q x Z)⁻¹ * Q)) by simp only [Matrix.mul_assoc],
    h.denominator_inv_commute_proj hx hZ hpd, ← Matrix.mul_assoc Q Q, h.qq, h.pp]
  simp only [Matrix.mul_assoc]
theorem Prj.posDef_one_sub_moebiusAction : (1 - (moebiusAction₂ P Q x Z)ᴴ * moebiusAction₂ P Q x Z).PosDef := by
  have u := (isUnit_iff_isUnit_det _).1 (h.unit hx hZ hpd)
  have e : moebiusAction₂ P Q x Z = P * (x * (Z + Q)) * Q * (dnm P Q x Z)⁻¹ := rfl
  have dd := h.dd hx hZ
  set D := dnm P Q x Z; set B := P * (x * (Z + Q)) * Q
  have e0 : 1 - Zᴴ * Z = Dᴴ * D - Bᴴ * B := eq_sub_of_add_eq dd.symm
  have f1 : (D⁻¹)ᴴ * (Dᴴ * D) * D⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ u, conjTranspose_one, Matrix.one_mul,
      mul_nonsing_inv _ u]
  have f2 : (D⁻¹)ᴴ * (Bᴴ * B) * D⁻¹ = (B * D⁻¹)ᴴ * (B * D⁻¹) := by
    rw [conjTranspose_mul B D⁻¹]; simp only [Matrix.mul_assoc]
  have e1 : 1 - (B * D⁻¹)ᴴ * (B * D⁻¹) = star D⁻¹ * (1 - Zᴴ * Z) * D⁻¹ := by
    rw [e0, star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, f1, f2]
  rw [e, e1]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ u))).2 hpd
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} {P Q : ComplexFinMatrix N} (h : Prj P Q)
include h
theorem Prj.moebiusAction_one {Z : ComplexFinMatrix N} (hZ : P * Z * Q = Z) : moebiusAction₂ P Q 1 Z = Z := by
  have e : Q * (1 * (Z + Q)) * Q + P = 1 := by
    rw [Matrix.one_mul, Matrix.mul_add, h.left_mul_point_eq_zero hZ, zero_add, h.qq, h.qq, add_comm, h.sum]
  rw [moebiusAction₂, e, inv_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul, hZ, h.pq, Matrix.zero_mul, add_zero]
theorem Prj.moebiusAction_mul_of_posDef {x x' Z : ComplexFinMatrix N} (hx' : x'ᴴ * (P - Q) * x' = P - Q) (hZ : P * Z * Q = Z)
    (hpd : (1 - Zᴴ * Z).PosDef) : moebiusAction₂ P Q (x * x') Z = moebiusAction₂ P Q x (moebiusAction₂ P Q x' Z) := by
  have u1 := (isUnit_iff_isUnit_det _).1 (h.unit hx' hZ hpd)
  have dq := h.denominator_inv_commute_proj hx' hZ hpd
  have hw := h.wq (x := x') hZ
  have qd : Q * dnm P Q x' Z = Q * (x' * (Z + Q)) := by
    rw [dnm, Matrix.mul_add, h.qp, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.qq, Matrix.mul_assoc, hw]
  have pd : P * dnm P Q x' Z = P := by
    rw [dnm, Matrix.mul_add, h.pp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.pq, Matrix.zero_mul, Matrix.zero_mul, zero_add]
  have e1 : moebiusAction₂ P Q x' Z = P * (x' * (Z + Q)) * (dnm P Q x' Z)⁻¹ := by
    rw [moebiusAction₂, Matrix.mul_assoc P _ Q, hw]; rfl
  have ed : moebiusAction₂ P Q (x * x') Z = P * ((x * x') * (Z + Q)) * Q * (Q * ((x * x') * (Z + Q)) * Q + P)⁻¹ := rfl
  have ew : x * (x' * (Z + Q)) = (x * x') * (Z + Q) := (Matrix.mul_assoc _ _ _).symm
  rw [ed, e1, moebiusAction₂]
  generalize dnm P Q x' Z = D1 at u1 dq qd pd
  generalize x' * (Z + Q) = W1 at hw qd ew
  generalize (x * x') * (Z + Q) = W at ew ⊢
  have hq : Q = Q * W1 * D1⁻¹ := by rw [← qd, Matrix.mul_assoc, mul_nonsing_inv _ u1, Matrix.mul_one]
  have hp : P * D1⁻¹ = P := calc
    P * D1⁻¹ = P * D1 * D1⁻¹ := by rw [pd]
    _ = P := by rw [Matrix.mul_assoc, mul_nonsing_inv _ u1, Matrix.mul_one]
  have A : P * W1 * D1⁻¹ + Q = W1 * D1⁻¹ := by
    conv_lhs => rw [hq]
    rw [← Matrix.add_mul, ← Matrix.add_mul, h.sum, Matrix.one_mul]
  have t1 : W * D1⁻¹ * Q = W * Q * D1⁻¹ := by rw [Matrix.mul_assoc, dq, ← Matrix.mul_assoc]
  have num : P * (W * D1⁻¹) * Q = P * W * Q * D1⁻¹ := by rw [Matrix.mul_assoc P, t1]; simp only [Matrix.mul_assoc]
  have den : Q * (W * D1⁻¹) * Q + P = (Q * W * Q + P) * D1⁻¹ := by
    rw [Matrix.add_mul, hp, Matrix.mul_assoc Q, t1]; simp only [Matrix.mul_assoc]
  rw [A, ← Matrix.mul_assoc x, ew, num, den, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u1,
    ← Matrix.mul_assoc (P * W * Q * D1⁻¹), Matrix.mul_assoc (P * W * Q) D1⁻¹ D1, nonsing_inv_mul _ u1, Matrix.mul_one]
theorem Prj.stab {x : ComplexFinMatrix N} (hx : xᴴ * (P - Q) * x = P - Q) (hx2 : x * (P - Q) * xᴴ = P - Q)
    (h0 : moebiusAction₂ P Q x 0 = 0) : x * xᴴ = 1 := by
  have hZ : P * (0 : ComplexFinMatrix N) * Q = 0 := by simp
  have hpd : (1 - (0 : ComplexFinMatrix N)ᴴ * 0).PosDef := by simpa using PosDef.one
  have u := (isUnit_iff_isUnit_det _).1 (h.unit hx hZ hpd)
  have hB : P * x * Q = 0 := by
    have e : moebiusAction₂ P Q x 0 * dnm P Q x 0 = P * (x * (0 + Q)) * Q := by
      rw [moebiusAction₂, ← dnm, Matrix.mul_assoc _ _ (dnm P Q x 0), nonsing_inv_mul _ u, Matrix.mul_one]
    rw [h0, Matrix.zero_mul, zero_add] at e
    rw [e, Matrix.mul_assoc P (x * Q) Q, Matrix.mul_assoc x Q Q, h.qq, ← Matrix.mul_assoc]
  have hB' : ∀ M, P * (x * (Q * M)) = 0 := fun M => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.zero_mul]
  have hBh0 : Q * (xᴴ * P) = 0 := by
    have := congrArg conjTranspose hB; simpa [conjTranspose_mul, h.ph, h.qh, Matrix.mul_assoc] using this
  have hBh : ∀ M, Q * (xᴴ * (P * M)) = 0 := fun M => by
    rw [← Matrix.mul_assoc xᴴ, ← Matrix.mul_assoc Q, hBh0, Matrix.zero_mul]
  set M1 := P * x * P; set M2 := Q * x * Q; set C := Q * x * P
  have m1 : M1 * M1ᴴ = P := by
    have := congrArg (fun T => P * T * P) hx2
    simp only [M1, conjTranspose_mul, h.ph, h.qh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h.pp', h.pp, h.pq',
      h.qp, hB', Matrix.mul_zero, sub_zero] at this ⊢
    exact this
  have m2 : M2ᴴ * M2 = Q := by
    have := congrArg (fun T => Q * T * Q) hx
    simp only [M2, conjTranspose_mul, h.ph, h.qh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h.qq', h.qq, h.qp',
      h.pq, hBh, Matrix.mul_zero, zero_sub, Matrix.neg_mul, Matrix.mul_neg, neg_inj] at this ⊢
    exact this
  have pm1 : P * M1 = M1 := by simp only [M1, ← Matrix.mul_assoc, h.pp]
  have m1p : M1 * P = M1 := by simp only [M1, Matrix.mul_assoc, h.pp]
  have m1' : M1ᴴ * M1 = P := blk h.pp h.ph pm1 m1p m1
  have m2' : M2 * M2ᴴ = Q := by
    have := blk h.qq h.qh (M := M2ᴴ) (by simp only [M2, conjTranspose_mul, h.qh, Matrix.mul_assoc, h.qq'])
      (by simp only [M2, conjTranspose_mul, h.qh, Matrix.mul_assoc, h.qq]) (by rw [conjTranspose_conjTranspose]; exact m2)
    rwa [conjTranspose_conjTranspose] at this
  have c0 : C * M1ᴴ = 0 := by
    have := congrArg (fun T => Q * T * P) hx2
    simp only [C, M1, conjTranspose_mul, h.ph, h.qh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h.qq', h.pp',
      h.qp, h.qp', h.pq', hB', hBh0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this ⊢
    exact this
  have hC : C = 0 := by
    calc C = C * (M1ᴴ * M1) := by rw [m1']; simp only [C, Matrix.mul_assoc, h.pp]
      _ = 0 := by rw [← Matrix.mul_assoc, c0, Matrix.zero_mul]
  have split : x = M1 + P * x * Q + C + M2 := by
    conv_lhs => rw [← Matrix.one_mul x, ← Matrix.mul_one (1 * x), ← h.sum]
    simp only [M1, C, M2, Matrix.add_mul, Matrix.mul_add]; abel
  rw [split, hB, hC, add_zero, add_zero, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, m1, m2', ← h.sum]
  have z1 : M1 * M2ᴴ = 0 := by simp only [M1, M2, conjTranspose_mul, h.qh, Matrix.mul_assoc, h.pq']; simp
  have z2 : M2 * M1ᴴ = 0 := by simp only [M1, M2, conjTranspose_mul, h.ph, Matrix.mul_assoc, h.qp']; simp
  rw [z1, z2]; abel
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix
open scoped MatrixOrder ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ}
theorem flip_S {S x : ComplexFinMatrix N} (hS : S * S = 1) (h : xᴴ * S * x = S) : x * S * xᴴ = S := by
  have h1 : (S * xᴴ * S) * x = 1 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, h, hS]
  have h2 := mul_eq_one_comm.1 h1
  calc x * S * xᴴ = x * (S * xᴴ * S) * S := by simp only [Matrix.mul_assoc, hS, Matrix.mul_one]
    _ = S := by rw [h2, Matrix.one_mul]
theorem comm_inv {A B : ComplexFinMatrix N} (hA : IsUnit A.det) (h : A * B = B * A) : A⁻¹ * B = B * A⁻¹ := by
  calc A⁻¹ * B = A⁻¹ * (B * A) * A⁻¹ := by
        rw [Matrix.mul_assoc A⁻¹ (B * A), Matrix.mul_assoc B A, mul_nonsing_inv _ hA, Matrix.mul_one]
    _ = _ := by rw [← h, ← Matrix.mul_assoc A⁻¹ A B, nonsing_inv_mul _ hA, Matrix.one_mul]
theorem sqrt_comm {A B : ComplexFinMatrix N} (h : A * B = B * A) : CFC.sqrt A * B = B * CFC.sqrt A := by
  rw [CFC.sqrt_eq_cfc]; exact Commute.cfc_nnreal h _
variable {P Q : ComplexFinMatrix N} (h : Prj P Q)
include h
theorem Prj.trans {Z : ComplexFinMatrix N} (hZ : P * Z * Q = Z) (hpd : (1 - Zᴴ * Z).PosDef) :
    ∃ x : ComplexFinMatrix N, xᴴ * (P - Q) * x = P - Q ∧ moebiusAction₂ P Q x 0 = Z := by
  set T := 1 - Zᴴ * Z
  have uT : IsUnit T.det := (isUnit_iff_isUnit_det _).1 hpd.isUnit
  have TT : T * T⁻¹ = 1 := mul_nonsing_inv _ uT
  have hzh : Zᴴ = Q * Zᴴ * P := by
    conv_lhs => rw [← hZ]
    rw [conjTranspose_mul, conjTranspose_mul, h.ph, h.qh, Matrix.mul_assoc]
  have pz := h.pz hZ; have zq := h.zq hZ; have qz := h.left_mul_point_eq_zero hZ; have zp := h.zp hZ
  have conjTranspose_mul_right_eq_zero : Zᴴ * Q = 0 := h.conjTranspose_mul_right_eq_zero hZ
  have pzh : P * Zᴴ = 0 := by rw [hzh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.pq, Matrix.zero_mul, Matrix.zero_mul]
  have zhp : Zᴴ * P = Zᴴ := by rw [hzh, Matrix.mul_assoc, h.pp]
  have qzh : Q * Zᴴ = Zᴴ := by rw [hzh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.qq]
  have zz : Z * Z = 0 := calc
    Z * Z = Z * Q * Z := by rw [zq]
    _ = 0 := by rw [Matrix.mul_assoc, qz, Matrix.mul_zero]
  set M := 1 + Z * T⁻¹ * Zᴴ
  have MT : (1 - Z * Zᴴ) * M = 1 := by
    have : (1 - Z * Zᴴ) * M = 1 - Z * Zᴴ + Z * (T * T⁻¹) * Zᴴ := by simp only [M, T]; noncomm_ring
    rw [this, TT, Matrix.mul_one]; abel
  have TM : M * (1 - Z * Zᴴ) = 1 := mul_eq_one_comm.1 MT
  have T0 : 0 ≤ T⁻¹ := hpd.inv.posSemidef.nonneg
  have M0 : 0 ≤ M := ((PosDef.one).add_posSemidef (hpd.inv.posSemidef.mul_mul_conjTranspose_same Z)).posSemidef.nonneg
  set d := CFC.sqrt T⁻¹; set a := CFC.sqrt M
  have dd : d * d = T⁻¹ := CFC.sqrt_mul_sqrt_self _ T0
  have aa : a * a = M := CFC.sqrt_mul_sqrt_self _ M0
  have dh : dᴴ = d := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg T⁻¹)).1
  have ah : aᴴ = a := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).1
  have dT : d * T = T * d := sqrt_comm (by rw [nonsing_inv_mul _ uT, TT])
  have aT : a * (1 - Z * Zᴴ) = (1 - Z * Zᴴ) * a := sqrt_comm (by rw [TM, MT])
  have TQ : T * Q = Q * T := by
    simp only [T, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, zq, ← Matrix.mul_assoc Q, qzh]
  have dQ : d * Q = Q * d := sqrt_comm (comm_inv uT TQ)
  have MP : M * P = P * M := by
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, zhp, ← Matrix.mul_assoc P Z, pz]
  have aP : a * P = P * a := sqrt_comm MP
  have hp1 : P = 1 - Q := eq_sub_of_add_eq h.sum
  have hq1 : Q = 1 - P := eq_sub_of_add_eq' h.sum
  have dP : d * P = P * d := by rw [hp1, Matrix.mul_sub, Matrix.sub_mul, dQ, Matrix.mul_one, Matrix.one_mul]
  have aQ : a * Q = Q * a := by rw [hq1, Matrix.mul_sub, Matrix.sub_mul, aP, Matrix.mul_one, Matrix.one_mul]
  have ata : a * (1 - Z * Zᴴ) * a = 1 := by rw [aT, Matrix.mul_assoc, aa, MT]
  have dtd : d * T * d = 1 := by rw [dT, Matrix.mul_assoc, dd, TT]
  set x := (P + Zᴴ) * a * P + (Q + Z) * d * Q
  have xh : xᴴ = P * a * (P + Z) + Q * d * (Q + Zᴴ) := by
    simp only [x, conjTranspose_add, conjTranspose_mul, ah, dh, h.ph, h.qh, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have k11 : (P + Z) * (P - Q) * (P + Zᴴ) = (1 - Z * Zᴴ) - Q := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.pp, h.pq, h.qp, h.qq, zp, zq, pz, qz, pzh,
      conjTranspose_mul_right_eq_zero, zhp, qzh, zz, Matrix.zero_mul, Matrix.mul_zero]
    rw [hp1]; abel
  have k12 : (P + Z) * (P - Q) * (Q + Z) = 0 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.pp, h.pq, h.qp, h.qq, zp, zq, pz, qz, pzh,
      conjTranspose_mul_right_eq_zero, zhp, qzh, zz, Matrix.zero_mul, Matrix.mul_zero]
    abel
  have k21 : (Q + Zᴴ) * (P - Q) * (P + Zᴴ) = 0 := by
    have := congrArg conjTranspose k12
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_add, conjTranspose_add, conjTranspose_sub, h.ph, h.qh,
      conjTranspose_zero, ← Matrix.mul_assoc] at this
  have k22 : (Q + Zᴴ) * (P - Q) * (Q + Z) = P - T := by
    simp only [T, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.pp, h.pq, h.qp, h.qq, zp, zq, pz, qz, pzh,
      conjTranspose_mul_right_eq_zero, zhp, qzh, zz, Matrix.zero_mul, Matrix.mul_zero]
    rw [hq1]; abel
  have hx : xᴴ * (P - Q) * x = P - Q := by
    rw [xh, show (P * a * (P + Z) + Q * d * (Q + Zᴴ)) * (P - Q) * ((P + Zᴴ) * a * P + (Q + Z) * d * Q) =
      P * a * ((P + Z) * (P - Q) * (P + Zᴴ)) * a * P + P * a * ((P + Z) * (P - Q) * (Q + Z)) * d * Q +
      Q * d * ((Q + Zᴴ) * (P - Q) * (P + Zᴴ)) * a * P + Q * d * ((Q + Zᴴ) * (P - Q) * (Q + Z)) * d * Q by noncomm_ring,
      k11, k12, k21, k22]
    have e1 : P * a * (1 - Z * Zᴴ - Q) * a * P = P := by
      rw [show P * a * (1 - Z * Zᴴ - Q) * a * P = P * (a * (1 - Z * Zᴴ) * a) * P - P * (a * Q) * a * P by noncomm_ring,
        ata, aQ, show P * (Q * a) * a * P = P * Q * (a * a * P) by noncomm_ring, h.pq]
      simp [h.pp]
    have e4 : Q * d * (P - T) * d * Q = -Q := by
      rw [show Q * d * (P - T) * d * Q = Q * (d * P) * d * Q - Q * (d * T * d) * Q by noncomm_ring,
        dtd, dP, show Q * (P * d) * d * Q = Q * P * (d * d * Q) by noncomm_ring, h.qp]
      simp [h.qq]
    rw [e1, e4]; simp [sub_eq_add_neg]
  refine ⟨x, hx, ?_⟩
  have hZ0 : P * (0 : ComplexFinMatrix N) * Q = 0 := by simp
  have u := (isUnit_iff_isUnit_det _).1 (h.unit hx hZ0 (by simpa using PosDef.one))
  have xQ : x * (0 + Q) = (Q + Z) * d * Q := by
    simp only [x, zero_add, Matrix.add_mul, Matrix.mul_assoc, h.pq, h.qq, Matrix.mul_zero, zero_add]
  have pqz : P * (Q + Z) = Z := by rw [Matrix.mul_add, h.pq, pz, zero_add]
  have qqz : Q * (Q + Z) = Q := by rw [Matrix.mul_add, h.qq, qz, add_zero]
  have hB : P * (x * (0 + Q)) * Q = Z * dnm P Q x 0 := by
    rw [dnm, xQ, Matrix.mul_add, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, qqz, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P,
      pqz, zp, add_zero]
    simp only [Matrix.mul_assoc, h.qq]; rw [← Matrix.mul_assoc Z Q, zq]
  rw [moebiusAction₂, ← dnm, hB, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
def PositiveSignProjection : ComplexFinMatrix N := diagonal fun a => if sg a = 1 then 1 else 0
def NegativeSignProjection : ComplexFinMatrix N := diagonal fun a => if sg a = 1 then 0 else 1
theorem prj : Prj (PositiveSignProjection sg) (NegativeSignProjection sg) where
  pp := by rw [PositiveSignProjection, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
  qq := by rw [NegativeSignProjection, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
  pq := by rw [PositiveSignProjection, NegativeSignProjection, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; funext a; split_ifs <;> simp
  qp := by rw [PositiveSignProjection, NegativeSignProjection, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; funext a; split_ifs <;> simp
  sum := by rw [PositiveSignProjection, NegativeSignProjection, diagonal_add, ← diagonal_one]; congr 1; funext a; split_ifs <;> simp
  ph := by simp [PositiveSignProjection, diagonal_conjTranspose]
  qh := by simp [NegativeSignProjection, diagonal_conjTranspose]
theorem signMatrix_eq_sub_projections : Sg sg = PositiveSignProjection sg - NegativeSignProjection sg := by
  rw [Sg, PositiveSignProjection, NegativeSignProjection, diagonal_sub]; congr 1; funext a
  rcases un (sg a) with h | h <;> simp [h]
def BlockCoordinateMatrix (y : NoncompactBasisIndex sg → ℝ) : ComplexFinMatrix N := ∑ i, y i • single i.a i.b (wv i.im)
def yc (Z : ComplexFinMatrix N) : NoncompactBasisIndex sg → ℝ := fun i => cv i.a i.b i.im Z
theorem cv_single_eq_ite (i j : NoncompactBasisIndex sg) : cv i.a i.b i.im (single j.a j.b (wv j.im)) = if j = i then 1 else 0 := by
  obtain ⟨a, b, m, ha, hb⟩ := i; obtain ⟨a', b', m', ha', hb'⟩ := j
  simp only [cv, single_apply]
  by_cases h : a' = a ∧ b' = b <;> cases m <;> cases m' <;> simp [h, wv, FlaggedIndexPair.eq_iff]
theorem entryCoordinate_add (a b : Fin N) (m : Bool) (Z W : ComplexFinMatrix N) : cv a b m (Z + W) = cv a b m Z + cv a b m W := by
  simp [cv, add_mul]
theorem entryCoordinate_smul (a b : Fin N) (m : Bool) (r : ℝ) (Z : ComplexFinMatrix N) : cv a b m (r • Z) = r * cv a b m Z := by
  simp [cv, mul_assoc]
theorem entryCoordinate_sum (a b : Fin N) (m : Bool) {α : Type} (s : Finset α) (f : α → ComplexFinMatrix N) :
    cv a b m (∑ j ∈ s, f j) = ∑ j ∈ s, cv a b m (f j) := by
  simp [cv, Matrix.sum_apply, Finset.sum_mul]
theorem yc_Zc_eq_self (y : NoncompactBasisIndex sg → ℝ) : yc sg (BlockCoordinateMatrix sg y) = y := by
  funext i
  simp only [yc, BlockCoordinateMatrix, entryCoordinate_sum, entryCoordinate_smul, cv_single_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem JP_mul_single (i : NoncompactBasisIndex sg) (w : ℂ) : PositiveSignProjection sg * single i.a i.b w = single i.a i.b w := by
  rw [PositiveSignProjection, ds, if_pos i.h.1, one_mul]
theorem single_mul_negativeSignProjection (i : NoncompactBasisIndex sg) (w : ℂ) : single i.a i.b w * NegativeSignProjection sg = single i.a i.b w := by
  rw [NegativeSignProjection, sd, if_neg (by rw [i.h.2]; exact units_int_one_ne_neg_one.symm), mul_one]
theorem JP_mul_Zc_mul_JQ (y : NoncompactBasisIndex sg → ℝ) : PositiveSignProjection sg * BlockCoordinateMatrix sg y * NegativeSignProjection sg = BlockCoordinateMatrix sg y := by
  simp only [BlockCoordinateMatrix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, JP_mul_single, single_mul_negativeSignProjection]
theorem Zc_yc_eq_self_of_block {Z : ComplexFinMatrix N} (hZ : PositiveSignProjection sg * Z * NegativeSignProjection sg = Z) : BlockCoordinateMatrix sg (yc sg Z) = Z := by
  have ent : ∀ c d, ¬ (sg c = 1 ∧ sg d = -1) → Z c d = 0 := fun c d hcd => by
    rw [← hZ]; simp only [PositiveSignProjection, NegativeSignProjection, mul_diagonal, diagonal_mul]
    rcases un (sg c) with hc | hc <;> rcases un (sg d) with hd | hd <;> simp_all
  have e : BlockCoordinateMatrix sg (yc sg Z) = ∑ a, ∑ b, if sg a = 1 ∧ sg b = -1 then single a b (Z a b) else 0 := by
    rw [BlockCoordinateMatrix]; simp only [yc]; rw [sum_flaggedIndexPair _ (fun a b m => cv a b m Z • single a b (wv m))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sum_bool_ite_zero]; congr 1
    ext c d; simp only [Fintype.sum_bool, cv, wv, if_true, Bool.false_eq_true, if_false, Matrix.add_apply, Matrix.smul_apply,
      single_apply]
    split_ifs <;> apply Complex.ext <;> simp
  rw [e]; ext c d
  rw [sA (fun x b => sg x = 1 ∧ sg b = -1) (fun x b => Z x b)]
  split_ifs with h
  · rfl
  · exact (ent c d h).symm
def moebiusCoordinateAction (M : ComplexFinMatrix N) (y : NoncompactBasisIndex sg → ℝ) : NoncompactBasisIndex sg → ℝ := yc sg (moebiusAction₂ (PositiveSignProjection sg) (NegativeSignProjection sg) M (BlockCoordinateMatrix sg y))
def BoundedSymmetricDomain : Set (NoncompactBasisIndex sg → ℝ) := {y | (1 - (BlockCoordinateMatrix sg y)ᴴ * BlockCoordinateMatrix sg y).PosDef}
theorem hxU (x : UC (Sg sg)) : (mat x)ᴴ * (PositiveSignProjection sg - NegativeSignProjection sg) * mat x = PositiveSignProjection sg - NegativeSignProjection sg := by
  rw [← signMatrix_eq_sub_projections]
  have := flip_S (x := (mat x)ᴴ) (Sg_mul_self₂ sg) (by rw [conjTranspose_conjTranspose]; exact mat_mem x)
  rwa [conjTranspose_conjTranspose] at this
theorem Zc_actU_eq_moebiusAction {x : UC (Sg sg)} {y : NoncompactBasisIndex sg → ℝ} (hy : y ∈ BoundedSymmetricDomain sg) :
    BlockCoordinateMatrix sg (moebiusCoordinateAction sg (mat x) y) = moebiusAction₂ (PositiveSignProjection sg) (NegativeSignProjection sg) (mat x) (BlockCoordinateMatrix sg y) :=
  Zc_yc_eq_self_of_block sg ((prj sg).mul_moebiusAction_mul_eq_self (hxU sg x) (JP_mul_Zc_mul_JQ sg y) hy)
theorem act_mem {x : UC (Sg sg)} {y : NoncompactBasisIndex sg → ℝ} (hy : y ∈ BoundedSymmetricDomain sg) : moebiusCoordinateAction sg (mat x) y ∈ BoundedSymmetricDomain sg := by
  rw [BoundedSymmetricDomain, Set.mem_setOf_eq, Zc_actU_eq_moebiusAction sg hy]; exact (prj sg).posDef_one_sub_moebiusAction (hxU sg x) (JP_mul_Zc_mul_JQ sg y) hy
theorem act_one (y : NoncompactBasisIndex sg → ℝ) : moebiusCoordinateAction sg 1 y = y := by
  rw [moebiusCoordinateAction, (prj sg).moebiusAction_one (JP_mul_Zc_mul_JQ sg y), yc_Zc_eq_self]
theorem act_mul (x x' : UC (Sg sg)) {y : NoncompactBasisIndex sg → ℝ} (hy : y ∈ BoundedSymmetricDomain sg) :
    moebiusCoordinateAction sg (mat x * mat x') y = moebiusCoordinateAction sg (mat x) (moebiusCoordinateAction sg (mat x') y) := by
  rw [moebiusCoordinateAction, (prj sg).moebiusAction_mul_of_posDef (hxU sg x') (JP_mul_Zc_mul_JQ sg y) hy, moebiusCoordinateAction, Zc_actU_eq_moebiusAction sg hy]
theorem act_stab {x : UC (Sg sg)} (h0 : moebiusCoordinateAction sg (mat x) 0 = 0) : x ∈ RealUnitaryMaximalCompact (Sg sg) := by
  rw [mem_realUnitaryMaximalCompact]
  have hZ0 : BlockCoordinateMatrix sg 0 = 0 := by simp [BlockCoordinateMatrix]
  have hpd : (0 : NoncompactBasisIndex sg → ℝ) ∈ BoundedSymmetricDomain sg := by rw [BoundedSymmetricDomain, Set.mem_setOf_eq, hZ0]; simpa using PosDef.one
  have := Zc_actU_eq_moebiusAction sg (x := x) hpd
  rw [h0, hZ0] at this
  refine (prj sg).stab (hxU sg x) ?_ ?_
  · rw [← signMatrix_eq_sub_projections]; exact mat_mem x
  · rw [← this]
theorem act_trans {y : NoncompactBasisIndex sg → ℝ} (hy : y ∈ BoundedSymmetricDomain sg) : ∃ x : UC (Sg sg), moebiusCoordinateAction sg (mat x) 0 = y := by
  obtain ⟨m, hm, hmob⟩ := (prj sg).trans (JP_mul_Zc_mul_JQ sg y) hy
  have hm' : m * Sg sg * mᴴ = Sg sg := by rw [signMatrix_eq_sub_projections]; exact flip_S (by rw [← signMatrix_eq_sub_projections]; exact Sg_mul_self₂ sg) hm
  refine ⟨mkU (hS sg) m hm', ?_⟩
  have hZ0 : BlockCoordinateMatrix sg 0 = 0 := by simp [BlockCoordinateMatrix]
  rw [moebiusCoordinateAction, mat_mkU, hZ0, hmob, yc_Zc_eq_self]
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
theorem commute_JP_of_mem_KC {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) : mat k * PositiveSignProjection sg = PositiveSignProjection sg * mat k := by
  have h : mat k * ((2 : ℂ) • PositiveSignProjection sg - 1) = ((2 : ℂ) • PositiveSignProjection sg - 1) * mat k := by
    have e : (2 : ℂ) • PositiveSignProjection sg - 1 = Sg sg := by
      rw [signMatrix_eq_sub_projections, show NegativeSignProjection sg = 1 - PositiveSignProjection sg from eq_sub_of_add_eq' (prj sg).sum, two_smul]; abel
    rw [e]; exact commute_Sg_of_mem_KC sg hk
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, sub_left_inj] at h
  exact smul_right_injective _ two_ne_zero h
theorem commute_JQ_of_mem_KC {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) : mat k * NegativeSignProjection sg = NegativeSignProjection sg * mat k := by
  rw [show NegativeSignProjection sg = 1 - PositiveSignProjection sg from eq_sub_of_add_eq' (prj sg).sum, Matrix.mul_sub, Matrix.sub_mul, commute_JP_of_mem_KC sg hk,
    Matrix.mul_one, Matrix.one_mul]
theorem Prj.moebiusAction_compact {P Q k Z : ComplexFinMatrix N} (h : Prj P Q) (hkP : k * P = P * k) (hkQ : k * Q = Q * k) (hkk : k * kᴴ = 1)
    (hZ : P * Z * Q = Z) : moebiusAction₂ P Q k Z = k * Z * kᴴ := by
  have hkP' : kᴴ * P = P * kᴴ := by
    have := congrArg conjTranspose hkP; rw [conjTranspose_mul, conjTranspose_mul, h.ph] at this; exact this.symm
  have hkQ' : kᴴ * Q = Q * kᴴ := by
    have := congrArg conjTranspose hkQ; rw [conjTranspose_mul, conjTranspose_mul, h.qh] at this; exact this.symm
  have num : P * (k * (Z + Q)) * Q = k * Z := by
    rw [← Matrix.mul_assoc, ← hkP, Matrix.mul_assoc k, Matrix.mul_assoc k, Matrix.mul_add, Matrix.add_mul, hZ,
      h.pq, Matrix.zero_mul, add_zero]
  have den : Q * (k * (Z + Q)) * Q + P = k * Q + P := by
    rw [← Matrix.mul_assoc, ← hkQ, Matrix.mul_assoc k, Matrix.mul_assoc k, Matrix.mul_add, Matrix.add_mul, h.left_mul_point_eq_zero hZ,
      Matrix.zero_mul, zero_add, h.qq, h.qq]
  have inv : (k * Q + P)⁻¹ = kᴴ * Q + P := by
    apply Matrix.inv_eq_right_inv
    have t1 : k * (Q * (kᴴ * Q)) = Q := by
      rw [hkQ', ← Matrix.mul_assoc Q Q, h.qq, ← Matrix.mul_assoc, hkQ, Matrix.mul_assoc, hkk, Matrix.mul_one]
    have t2 : k * Q * P = 0 := by rw [Matrix.mul_assoc, h.qp, Matrix.mul_zero]
    have t3 : P * (kᴴ * Q) = 0 := by rw [← Matrix.mul_assoc, ← hkP', Matrix.mul_assoc, h.pq, Matrix.mul_zero]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc k Q (kᴴ * Q), t1, t2, t3, h.pp, add_zero, zero_add,
      add_comm, h.sum]
  rw [moebiusAction₂, num, den, inv, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_assoc k Z P, h.zp hZ, Matrix.mul_zero,
    add_zero, Matrix.mul_assoc (k * Z) kᴴ Q, hkQ', ← Matrix.mul_assoc, Matrix.mul_assoc k Z Q, h.zq hZ]
theorem hermitian_yc_eq_cp_add_conjTranspose {W : ComplexFinMatrix N} (hW : PositiveSignProjection sg * W * NegativeSignProjection sg = W) (i : NoncompactBasisIndex sg) : yc sg W i = cp sg i (W + Wᴴ) := by
  have e : W i.b i.a = 0 := by
    rw [← hW]; simp only [PositiveSignProjection, NegativeSignProjection, mul_diagonal, diagonal_mul, i.h.2, units_int_one_ne_neg_one.symm, if_false]; simp
  simp only [yc, cp, entryCoordinate_add]
  have : cv i.a i.b i.im Wᴴ = 0 := by simp [cv, conjTranspose_apply, e]
  rw [this, add_zero]
theorem hermitian_Zc_add_conjTranspose_eq_sum (y : NoncompactBasisIndex sg → ℝ) : BlockCoordinateMatrix sg y + (BlockCoordinateMatrix sg y)ᴴ = ∑ j, y j • Y sg j := by
  simp only [BlockCoordinateMatrix, conjTranspose_sum, conjTranspose_smul, star_trivial, ← Finset.sum_add_distrib, ← smul_add, Y, yv]
theorem act_K {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (y : NoncompactBasisIndex sg → ℝ) : moebiusCoordinateAction sg (mat k) y = unitaryAdjointP sg k *ᵥ y := by
  have hkk : mat k * (mat k)ᴴ = 1 := mem_realUnitaryMaximalCompact.1 hk
  have hm := (prj sg).moebiusAction_compact (commute_JP_of_mem_KC sg hk) (commute_JQ_of_mem_KC sg hk) hkk (JP_mul_Zc_mul_JQ sg y)
  have hpq : PositiveSignProjection sg * (mat k * BlockCoordinateMatrix sg y * (mat k)ᴴ) * NegativeSignProjection sg = mat k * BlockCoordinateMatrix sg y * (mat k)ᴴ := by
    have hkQ' : (mat k)ᴴ * NegativeSignProjection sg = NegativeSignProjection sg * (mat k)ᴴ := by
      have := congrArg conjTranspose (commute_JQ_of_mem_KC sg hk); rw [conjTranspose_mul, conjTranspose_mul, (prj sg).qh] at this
      exact this.symm
    calc PositiveSignProjection sg * (mat k * BlockCoordinateMatrix sg y * (mat k)ᴴ) * NegativeSignProjection sg = (PositiveSignProjection sg * mat k) * BlockCoordinateMatrix sg y * ((mat k)ᴴ * NegativeSignProjection sg) := by
          simp only [Matrix.mul_assoc]
      _ = mat k * (PositiveSignProjection sg * BlockCoordinateMatrix sg y * NegativeSignProjection sg) * (mat k)ᴴ := by rw [← commute_JP_of_mem_KC sg hk, hkQ']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [JP_mul_Zc_mul_JQ]
  funext i
  rw [moebiusCoordinateAction, hm, hermitian_yc_eq_cp_add_conjTranspose sg hpq, show mat k * BlockCoordinateMatrix sg y * (mat k)ᴴ + (mat k * BlockCoordinateMatrix sg y * (mat k)ᴴ)ᴴ =
    mat k * (BlockCoordinateMatrix sg y + (BlockCoordinateMatrix sg y)ᴴ) * (mat k)ᴴ by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; noncomm_ring,
    hermitian_Zc_add_conjTranspose_eq_sum, Matrix.mul_sum, Finset.sum_mul]
  simp only [cp, entryCoordinate_sum, Matrix.mul_smul, Matrix.smul_mul, entryCoordinate_smul, mulVec, dotProduct, unitaryAdjointP, of_apply]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker
open scoped ComplexOrder Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
def blockCoordinateLinearMap : ComplexFinMatrix N →ₗ[ℝ] (NoncompactBasisIndex sg → ℝ) where
  toFun := yc sg
  map_add' Z W := funext fun i => entryCoordinate_add _ _ _ Z W
  map_smul' r Z := funext fun i => entryCoordinate_smul _ _ _ r Z
def ZcL : (NoncompactBasisIndex sg → ℝ) →ₗ[ℝ] ComplexFinMatrix N where
  toFun := BlockCoordinateMatrix sg
  map_add' y y' := by simp [BlockCoordinateMatrix, add_smul, Finset.sum_add_distrib]
  map_smul' r y := by simp [BlockCoordinateMatrix, Finset.smul_sum, smul_smul, mul_assoc]
theorem contDiffAt_moebiusCoordinateAction (x : UC (Sg sg)) {y : NoncompactBasisIndex sg → ℝ} (hy : y ∈ BoundedSymmetricDomain sg) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun p : ComplexFinMatrix N × (NoncompactBasisIndex sg → ℝ) => moebiusCoordinateAction sg p.1 p.2) (mat x, y) := by
  have u := (prj sg).unit (hxU sg x) (JP_mul_Zc_mul_JQ sg y) hy
  let yL := LinearMap.toContinuousLinearMap (blockCoordinateLinearMap sg)
  let zL := LinearMap.toContinuousLinearMap (ZcL sg)
  have e : (fun p : ComplexFinMatrix N × (NoncompactBasisIndex sg → ℝ) => moebiusCoordinateAction sg p.1 p.2) = fun p => yL (PositiveSignProjection sg * (p.1 * (zL p.2 + NegativeSignProjection sg)) * NegativeSignProjection sg *
      Ring.inverse (NegativeSignProjection sg * (p.1 * (zL p.2 + NegativeSignProjection sg)) * NegativeSignProjection sg + PositiveSignProjection sg)) := by
    funext p; simp [moebiusCoordinateAction, moebiusAction₂, nonsing_inv_eq_ringInverse, yL, zL, blockCoordinateLinearMap, ZcL]
  rw [e]
  have hW : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ComplexFinMatrix N × (NoncompactBasisIndex sg → ℝ) => p.1 * (zL p.2 + NegativeSignProjection sg)) :=
    contDiff_fst.mul ((zL.contDiff.comp contDiff_snd).add contDiff_const)
  have hN := (contDiff_const (c := PositiveSignProjection sg)).mul hW |>.mul (contDiff_const (c := NegativeSignProjection sg))
  have hD := ((contDiff_const (c := NegativeSignProjection sg)).mul hW |>.mul (contDiff_const (c := NegativeSignProjection sg))).add (contDiff_const (c := PositiveSignProjection sg))
  have hinv : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Ring.inverse (NegativeSignProjection sg * (mat x * (zL y + NegativeSignProjection sg)) * NegativeSignProjection sg + PositiveSignProjection sg) := by
    obtain ⟨v, hv⟩ := u; rw [dnm] at hv; rw [show zL y = BlockCoordinateMatrix sg y from rfl, ← hv]; exact contDiffAt_ringInverse ℝ v
  have hc : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun p : ComplexFinMatrix N × (NoncompactBasisIndex sg → ℝ) =>
      Ring.inverse (NegativeSignProjection sg * (p.1 * (zL p.2 + NegativeSignProjection sg)) * NegativeSignProjection sg + PositiveSignProjection sg)) (mat x, y) :=
    ContDiffAt.comp (g := Ring.inverse) (mat x, y) hinv hD.contDiffAt
  exact yL.contDiff.contDiffAt.comp (mat x, y) (hN.contDiffAt.mul hc)
theorem JP_mul_Y_mul_JQ_eq_single (i : NoncompactBasisIndex sg) : PositiveSignProjection sg * (Y sg i * NegativeSignProjection sg) * NegativeSignProjection sg = single i.a i.b (wv i.im) := by
  have h1 : PositiveSignProjection sg * single i.b i.a (star (wv i.im)) = 0 := by
    rw [PositiveSignProjection, ds, if_neg (by rw [i.h.2]; exact units_int_one_ne_neg_one.symm), zero_mul]; ext; simp [single_apply]
  rw [Matrix.mul_assoc (PositiveSignProjection sg) (Y sg i * NegativeSignProjection sg), Matrix.mul_assoc (Y sg i), (prj sg).qq, Y, yv, conjTranspose_single,
    Matrix.add_mul, single_mul_negativeSignProjection, Matrix.mul_add, JP_mul_single, ← Matrix.mul_assoc, h1, Matrix.zero_mul, add_zero]
theorem act_Y (i : NoncompactBasisIndex sg) (X : gU sg) (hX : X.1 = Y sg i) :
    HasDerivAt (fun t => moebiusCoordinateAction sg (mat (exU sg X t)) 0) (Pi.single i 1) 0 := by
  let yL := LinearMap.toContinuousLinearMap (blockCoordinateLinearMap sg)
  have hZ0 : BlockCoordinateMatrix sg 0 = 0 := by simp [BlockCoordinateMatrix]
  have e : (fun t => moebiusCoordinateAction sg (mat (exU sg X t)) 0) = fun t => yL ((PositiveSignProjection sg * (NormedSpace.exp (t • X.1) * NegativeSignProjection sg) * NegativeSignProjection sg) *
      Ring.inverse (NegativeSignProjection sg * (NormedSpace.exp (t • X.1) * NegativeSignProjection sg) * NegativeSignProjection sg + PositiveSignProjection sg)) := by
    funext t; simp [moebiusCoordinateAction, moebiusAction₂, nonsing_inv_eq_ringInverse, yL, blockCoordinateLinearMap, mat_exU, hZ0]
  rw [e]
  have he : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X.1)) X.1 0 := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) X.1 (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this; exact this
  have hf : HasDerivAt (fun t : ℝ => PositiveSignProjection sg * (NormedSpace.exp (t • X.1) * NegativeSignProjection sg) * NegativeSignProjection sg) (PositiveSignProjection sg * (X.1 * NegativeSignProjection sg) * NegativeSignProjection sg) 0 :=
    ((he.mul_const (NegativeSignProjection sg)).const_mul (PositiveSignProjection sg)).mul_const (NegativeSignProjection sg)
  have hh : HasDerivAt (fun t : ℝ => NegativeSignProjection sg * (NormedSpace.exp (t • X.1) * NegativeSignProjection sg) * NegativeSignProjection sg + PositiveSignProjection sg) (NegativeSignProjection sg * (X.1 * NegativeSignProjection sg) * NegativeSignProjection sg) 0 :=
    (((he.mul_const (NegativeSignProjection sg)).const_mul (NegativeSignProjection sg)).mul_const (NegativeSignProjection sg)).add_const (PositiveSignProjection sg)
  have h1 : NegativeSignProjection sg * (NormedSpace.exp ((0 : ℝ) • X.1) * NegativeSignProjection sg) * NegativeSignProjection sg + PositiveSignProjection sg = ((1 : (ComplexFinMatrix N)ˣ) : ComplexFinMatrix N) := by
    rw [add_comm]; simp [(prj sg).qq, (prj sg).sum]
  have hg0 : HasFDerivAt (𝕜 := ℝ) Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ (ComplexFinMatrix N)) (((1 : (ComplexFinMatrix N)ˣ)⁻¹ : (ComplexFinMatrix N)ˣ) : ComplexFinMatrix N) (((1 : (ComplexFinMatrix N)ˣ)⁻¹ : (ComplexFinMatrix N)ˣ) : ComplexFinMatrix N))
      (NegativeSignProjection sg * (NormedSpace.exp ((0 : ℝ) • X.1) * NegativeSignProjection sg) * NegativeSignProjection sg + PositiveSignProjection sg) := by
    rw [h1]; exact hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (ComplexFinMatrix N)ˣ)
  have hg := hg0.comp_hasDerivAt (0 : ℝ) hh
  have hp := yL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf.mul hg)
  refine hp.congr_deriv ?_
  have f0 : PositiveSignProjection sg * (NormedSpace.exp ((0 : ℝ) • X.1) * NegativeSignProjection sg) * NegativeSignProjection sg = 0 := by
    simp [(prj sg).pq]
  simp only [Function.comp_apply, f0, Matrix.zero_mul, add_zero]
  rw [h1, Units.val_one, Ring.inverse_one, Matrix.mul_one, hX, JP_mul_Y_mul_JQ_eq_single]
  funext j
  show yc sg _ j = _
  simp only [yc, cv_single_eq_ite, Pi.single_apply, eq_comm]
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker Topology
open scoped ComplexOrder Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
theorem entry_le (M : ComplexFinMatrix N) (i j : Fin N) : ‖M i j‖ ≤ 1 + ‖(M * Mᴴ) i i‖ := by
  have e : (M * Mᴴ) i i = ((∑ k, ‖M i k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : ‖M i j‖ ^ 2 ≤ ∑ k, ‖M i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖M i k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ j)
  have h2 : ‖(M * Mᴴ) i i‖ = ∑ k, ‖M i k‖ ^ 2 := by
    rw [e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => by positivity)]
  rw [h2]; nlinarith [norm_nonneg (M i j)]
def NegativeBlockGram (y : NoncompactBasisIndex sg → ℝ) : ComplexFinMatrix N := (BlockCoordinateMatrix sg y + 1) * (1 - (BlockCoordinateMatrix sg y)ᴴ * BlockCoordinateMatrix sg y)⁻¹ * (BlockCoordinateMatrix sg y + 1)ᴴ - (BlockCoordinateMatrix sg y + 1) * PositiveSignProjection sg -
  PositiveSignProjection sg * (BlockCoordinateMatrix sg y + 1)ᴴ + PositiveSignProjection sg
theorem zero_mem_boundedSymmetricDomain : (0 : NoncompactBasisIndex sg → ℝ) ∈ BoundedSymmetricDomain sg := by
  have hZ0 : BlockCoordinateMatrix sg 0 = 0 := by simp [BlockCoordinateMatrix]
  rw [BoundedSymmetricDomain, Set.mem_ofPred_eq, hZ0]; simpa using PosDef.one
theorem mul_conjTranspose_eq_negativeBlockGram (x : UC (Sg sg)) : (mat x * NegativeSignProjection sg) * (mat x * NegativeSignProjection sg)ᴴ = NegativeBlockGram sg (moebiusCoordinateAction sg (mat x) 0) := by
  have h := prj sg
  have hZ0 : BlockCoordinateMatrix sg 0 = 0 := by simp [BlockCoordinateMatrix]
  have hZ : PositiveSignProjection sg * (0 : ComplexFinMatrix N) * NegativeSignProjection sg = 0 := by simp
  have hpd : (1 - (0 : ComplexFinMatrix N)ᴴ * 0).PosDef := by simpa using PosDef.one
  have u := (isUnit_iff_isUnit_det _).1 (h.unit (hxU sg x) hZ hpd)
  have dd := h.dd (hxU sg x) hZ
  have hz := Zc_actU_eq_moebiusAction sg (x := x) (zero_mem_boundedSymmetricDomain sg)
  rw [hZ0] at hz
  rw [NegativeBlockGram, hz]
  have em : moebiusAction₂ (PositiveSignProjection sg) (NegativeSignProjection sg) (mat x) 0 = PositiveSignProjection sg * (mat x * (0 + NegativeSignProjection sg)) * NegativeSignProjection sg * (dnm (PositiveSignProjection sg) (NegativeSignProjection sg) (mat x) 0)⁻¹ := rfl
  rw [em]
  have eB : PositiveSignProjection sg * (mat x * (0 + NegativeSignProjection sg)) * NegativeSignProjection sg = PositiveSignProjection sg * mat x * NegativeSignProjection sg := by
    rw [zero_add, Matrix.mul_assoc _ (mat x * NegativeSignProjection sg), Matrix.mul_assoc (mat x), h.qq, ← Matrix.mul_assoc]
  have eD : dnm (PositiveSignProjection sg) (NegativeSignProjection sg) (mat x) 0 = NegativeSignProjection sg * mat x * NegativeSignProjection sg + PositiveSignProjection sg := by
    rw [dnm, zero_add, Matrix.mul_assoc _ (mat x * NegativeSignProjection sg), Matrix.mul_assoc (mat x), h.qq, ← Matrix.mul_assoc]
  rw [eB, eD]; rw [eD] at u dd; rw [eB] at dd
  set D := NegativeSignProjection sg * mat x * NegativeSignProjection sg + PositiveSignProjection sg
  set B := PositiveSignProjection sg * mat x * NegativeSignProjection sg
  have dd' : Bᴴ * B = Dᴴ * D - 1 := by rw [dd]; simp
  have hinv : (1 - (B * D⁻¹)ᴴ * (B * D⁻¹))⁻¹ = D * Dᴴ := by
    apply Matrix.inv_eq_right_inv
    have e1 : (D⁻¹)ᴴ * Dᴴ = 1 := by rw [← conjTranspose_mul, mul_nonsing_inv _ u, conjTranspose_one]
    rw [conjTranspose_mul, show (1 - (D⁻¹)ᴴ * Bᴴ * (B * D⁻¹)) * (D * Dᴴ) = D * Dᴴ - (D⁻¹)ᴴ * (Bᴴ * B) * (D⁻¹ * D) * Dᴴ by
      noncomm_ring, nonsing_inv_mul _ u, Matrix.mul_one, dd', Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e1,
      Matrix.one_mul, Matrix.mul_one, e1]; abel
  have hxq : mat x * NegativeSignProjection sg = (B * D⁻¹ + 1) * D - PositiveSignProjection sg := by
    rw [Matrix.add_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, Matrix.one_mul]
    conv_lhs => rw [h.split (mat x * NegativeSignProjection sg)]
    simp only [B, D, Matrix.mul_assoc]; abel
  have hDP : D * PositiveSignProjection sg = PositiveSignProjection sg := by
    simp only [D, Matrix.add_mul, Matrix.mul_assoc, h.qp, Matrix.mul_zero, h.pp, zero_add]
  have hPD : PositiveSignProjection sg * Dᴴ = PositiveSignProjection sg := by
    rw [← h.ph, ← conjTranspose_mul, hDP]
  rw [hxq, hinv]
  calc ((B * D⁻¹ + 1) * D - PositiveSignProjection sg) * ((B * D⁻¹ + 1) * D - PositiveSignProjection sg)ᴴ =
      (B * D⁻¹ + 1) * (D * Dᴴ) * (B * D⁻¹ + 1)ᴴ - (B * D⁻¹ + 1) * (D * PositiveSignProjection sg) - (PositiveSignProjection sg * Dᴴ) * (B * D⁻¹ + 1)ᴴ +
        PositiveSignProjection sg * PositiveSignProjection sg := by
        rw [conjTranspose_sub, conjTranspose_mul, h.ph]; noncomm_ring
    _ = _ := by rw [hDP, hPD, h.pp]
theorem positiveBlock_gram_eq_sign_add_negativeBlock (x : UC (Sg sg)) :
    (mat x * PositiveSignProjection sg) * (mat x * PositiveSignProjection sg)ᴴ = (PositiveSignProjection sg - NegativeSignProjection sg) + (mat x * NegativeSignProjection sg) * (mat x * NegativeSignProjection sg)ᴴ := by
  have h := prj sg
  have m : mat x * (PositiveSignProjection sg - NegativeSignProjection sg) * (mat x)ᴴ = PositiveSignProjection sg - NegativeSignProjection sg := by rw [← signMatrix_eq_sub_projections]; exact mat_mem x
  rw [conjTranspose_mul, conjTranspose_mul, h.ph, h.qh, ← m]
  have e1 : mat x * PositiveSignProjection sg * (PositiveSignProjection sg * (mat x)ᴴ) = mat x * PositiveSignProjection sg * (mat x)ᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (mat x), h.pp]
  have e2 : mat x * NegativeSignProjection sg * (NegativeSignProjection sg * (mat x)ᴴ) = mat x * NegativeSignProjection sg * (mat x)ᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (mat x), h.qq]
  rw [e1, e2, Matrix.mul_sub, Matrix.sub_mul]; abel
theorem continuous_Zc : Continuous (BlockCoordinateMatrix sg) := (ZcL sg).continuous_of_finiteDimensional
theorem continuousAt_negativeBlockGram {y : NoncompactBasisIndex sg → ℝ} (hy : y ∈ BoundedSymmetricDomain sg) : ContinuousAt (NegativeBlockGram sg) y := by
  have hc : Continuous fun y => 1 - (BlockCoordinateMatrix sg y)ᴴ * BlockCoordinateMatrix sg y :=
    continuous_const.sub ((continuous_Zc sg).matrix_conjTranspose.matrix_mul (continuous_Zc sg))
  have hi : ContinuousAt (fun y => (1 - (BlockCoordinateMatrix sg y)ᴴ * BlockCoordinateMatrix sg y)⁻¹) y := by
    refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) hc.continuousAt
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hy.isUnit.map detMonoidHom).ne_zero
  let G : ComplexFinMatrix N × ComplexFinMatrix N → ComplexFinMatrix N := fun p => (p.1 + 1) * p.2 * (p.1 + 1)ᴴ - (p.1 + 1) * PositiveSignProjection sg - PositiveSignProjection sg * (p.1 + 1)ᴴ + PositiveSignProjection sg
  have hG : Continuous G := by
    have h1 : Continuous fun p : ComplexFinMatrix N × ComplexFinMatrix N => p.1 + 1 := continuous_fst.add continuous_const
    exact (((h1.matrix_mul continuous_snd).matrix_mul h1.matrix_conjTranspose).sub (h1.matrix_mul continuous_const)).sub
      (continuous_const.matrix_mul h1.matrix_conjTranspose) |>.add continuous_const
  have e : NegativeBlockGram sg = G ∘ fun y => (BlockCoordinateMatrix sg y, (1 - (BlockCoordinateMatrix sg y)ᴴ * BlockCoordinateMatrix sg y)⁻¹) := rfl
  rw [e]
  exact hG.continuousAt.comp ((continuous_Zc sg).continuousAt.prodMk hi)
theorem act_cont : Continuous fun x : UC (Sg sg) => moebiusCoordinateAction sg (mat x) 0 :=
  continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := fun x : UC (Sg sg) => (mat x, (0 : NoncompactBasisIndex sg → ℝ)))
    (g := fun p : ComplexFinMatrix N × (NoncompactBasisIndex sg → ℝ) => moebiusCoordinateAction sg p.1 p.2) (contDiffAt_moebiusCoordinateAction sg x (zero_mem_boundedSymmetricDomain sg)).continuousAt
    ((continuous_unitary_mat (S := Sg sg)).prodMk continuous_const).continuousAt
theorem sgn_le (i : Fin N) : ‖(PositiveSignProjection sg - NegativeSignProjection sg) i i‖ ≤ 1 := by
  simp only [PositiveSignProjection, NegativeSignProjection, Matrix.sub_apply, diagonal_apply_eq]; split_ifs <;> simp
theorem proper_U {Q : Set (NoncompactBasisIndex sg → ℝ)} (hQU : Q ⊆ BoundedSymmetricDomain sg) (hQ : IsCompact Q) :
    IsCompact {x : UC (Sg sg) | moebiusCoordinateAction sg (mat x) 0 ∈ Q} := by
  let Φ : (NoncompactBasisIndex sg → ℝ) → ℝ := (fun M : ComplexFinMatrix N => ∑ i, ‖M i i‖) ∘ NegativeBlockGram sg
  have hΦ : Continuous (fun M : ComplexFinMatrix N => ∑ i, ‖M i i‖) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (continuous_apply i)).norm
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (f := Φ) fun y hy =>
    (ContinuousAt.comp hΦ.continuousAt (continuousAt_negativeBlockGram sg (hQU hy))).continuousWithinAt
  have hb : ∀ x : UC (Sg sg), moebiusCoordinateAction sg (mat x) 0 ∈ Q → ∀ i j, ‖mat x i j‖ ≤ 3 + 2 * C := by
    intro x hx i j
    have hF : ‖NegativeBlockGram sg (moebiusCoordinateAction sg (mat x) 0) i i‖ ≤ C := by
      refine le_trans ?_ ((le_abs_self _).trans (hC _ hx))
      exact Finset.single_le_sum (f := fun i => ‖NegativeBlockGram sg (moebiusCoordinateAction sg (mat x) 0) i i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have e : mat x i j = (mat x * PositiveSignProjection sg) i j + (mat x * NegativeSignProjection sg) i j := by
      rw [← Matrix.add_apply, ← Matrix.mul_add, (prj sg).sum, Matrix.mul_one]
    have h1 := entry_le (mat x * PositiveSignProjection sg) i j
    have h2 := entry_le (mat x * NegativeSignProjection sg) i j
    rw [positiveBlock_gram_eq_sign_add_negativeBlock, Matrix.add_apply, mul_conjTranspose_eq_negativeBlockGram] at h1
    rw [mul_conjTranspose_eq_negativeBlockGram] at h2
    have h3 := norm_add_le ((PositiveSignProjection sg - NegativeSignProjection sg) i i) (NegativeBlockGram sg (moebiusCoordinateAction sg (mat x) 0) i i)
    rw [e]
    linarith [norm_add_le ((mat x * PositiveSignProjection sg) i j) ((mat x * NegativeSignProjection sg) i j), sgn_le sg i]
  have hsub : {x : UC (Sg sg) | moebiusCoordinateAction sg (mat x) 0 ∈ Q} ⊆ {g | nrm g ≤ 1 + (Fintype.card (Fin N) : ℝ) ^ 2 * (3 + 2 * C)} := by
    intro x hx
    show nrm x ≤ _
    rw [nrm_eq]
    have := n1_le (M := mat x) (hb x hx)
    linarith
  exact (ball_compact (hS sg) _).of_isClosed_subset (hQ.isClosed.preimage (act_cont sg)) hsub
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker Topology Filter
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
def qf (Z : ComplexFinMatrix N) (v : Fin N → ℂ) : ℝ := (star v ⬝ᵥ ((1 - Zᴴ * Z) *ᵥ v)).re
theorem continuous_contractionQuadraticForm : Continuous fun p : ComplexFinMatrix N × (Fin N → ℂ) => qf p.1 p.2 := by
  unfold qf
  fun_prop
theorem contractionQuadraticForm_smul (Z : ComplexFinMatrix N) (c : ℂ) (v : Fin N → ℂ) : qf Z (c • v) = ‖c‖ ^ 2 * qf Z v := by
  simp only [qf, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
theorem herm_Z (Z : ComplexFinMatrix N) : (1 - Zᴴ * Z).IsHermitian := by
  simp [IsHermitian, conjTranspose_sub, conjTranspose_mul]
theorem posDef_one_sub_iff_pos_on_sphere (Z : ComplexFinMatrix N) : (1 - Zᴴ * Z).PosDef ↔ ∀ v ∈ Metric.sphere (0 : Fin N → ℂ) 1, 0 < qf Z v := by
  rw [posDef_iff_dotProduct_mulVec]
  have hr : ∀ v, star v ⬝ᵥ ((1 - Zᴴ * Z) *ᵥ v) = (qf Z v : ℂ) := fun v => by
    have him := (herm_Z Z).im_star_dotProduct_mulVec_self v
    apply Complex.ext <;> simp [qf]; exact him
  constructor
  · rintro ⟨-, h⟩ v hv
    have := h (x := v) (by rintro rfl; simp at hv)
    rw [hr] at this; exact_mod_cast this
  · intro h
    refine ⟨herm_Z Z, fun v hv => ?_⟩
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hu : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : Fin N → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul]; simp [hn]
    have := h _ hu
    rw [contractionQuadraticForm_smul] at this
    rw [hr]
    have : 0 < qf Z v := by
      have hp : 0 < ‖((‖v‖⁻¹ : ℝ) : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.2 (by simpa using hn)) 2
      exact pos_of_mul_pos_right this hp.le
    exact_mod_cast this
theorem isOpen_boundedSymmetricDomain : IsOpen (BoundedSymmetricDomain sg) := by
  rw [isOpen_iff_eventually]
  intro y hy
  have hy' := (posDef_one_sub_iff_pos_on_sphere _).1 hy
  have hK : IsCompact (Metric.sphere (0 : Fin N → ℂ) 1) := isCompact_sphere 0 1
  have hc : Continuous fun p : (NoncompactBasisIndex sg → ℝ) × (Fin N → ℂ) => qf (BlockCoordinateMatrix sg p.1) p.2 :=
    continuous_contractionQuadraticForm.comp ((continuous_Zc sg).prodMap continuous_id)
  have := hK.eventually_forall_of_forall_eventually (x₀ := y) (P := fun y v => 0 < qf (BlockCoordinateMatrix sg y) v)
    fun v hv => hc.continuousAt.eventually (lt_mem_nhds (hy' v hv))
  filter_upwards [this] with y' hy'
  exact (posDef_one_sub_iff_pos_on_sphere _).2 hy'
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
abbrev ComplexMatrixUnit (a b : Fin N) : ComplexFinMatrix N := single a b 1
theorem single_eq_smul_matrixUnit (a b : Fin N) (c : ℂ) : single a b c = c • (ComplexMatrixUnit a b : ComplexFinMatrix N) := by
  rw [ComplexMatrixUnit, smul_single, smul_eq_mul, mul_one]
theorem yv_false_eq (a b : Fin N) : yv a b false = ComplexMatrixUnit a b + ComplexMatrixUnit b a := by
  simp [yv, wv, ComplexMatrixUnit, conjTranspose_single]
theorem yv_true_eq₂ (a b : Fin N) : yv a b true = Complex.I • ComplexMatrixUnit a b + (-Complex.I) • ComplexMatrixUnit b a := by
  show single a b Complex.I + (single a b Complex.I)ᴴ = _
  rw [conjTranspose_single, single_eq_smul_matrixUnit a b, single_eq_smul_matrixUnit b a, Complex.star_def, Complex.conj_I]
theorem skewBasis_false_eq (a b : Fin N) : xv a b (wv false) = ComplexMatrixUnit a b - ComplexMatrixUnit b a := by
  simp [xv, wv, ComplexMatrixUnit, conjTranspose_single]
theorem skewBasis_true_eq (a b : Fin N) : xv a b (wv true) = Complex.I • ComplexMatrixUnit a b + Complex.I • ComplexMatrixUnit b a := by
  show single a b Complex.I - (single a b Complex.I)ᴴ = _
  rw [conjTranspose_single, single_eq_smul_matrixUnit a b, single_eq_smul_matrixUnit b a, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
theorem xv_diag_eq_smul_Eu (a : Fin N) : xv a a (Complex.I / Real.sqrt 2) = (Complex.I * Real.sqrt 2) • ComplexMatrixUnit a a := by
  have h3 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by rw [← Complex.ofReal_mul]; simp
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  rw [xv, conjTranspose_single, single_eq_smul_matrixUnit a a (Complex.I / Real.sqrt 2), single_eq_smul_matrixUnit a a (star _), ← sub_smul]
  congr 1
  simp only [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  field_simp; rw [pow_two, h3]; ring
section cas
variable {R : Type} [Ring R] [Algebra ℂ R] (L : ComplexFinMatrix N →ₗ[ℂ] R)
def fE (c e : Fin N) : R := L (ComplexMatrixUnit e c) * L (ComplexMatrixUnit c e)
theorem I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
theorem pair_y (a b : Fin N) : ∑ m, L (yv a b m) * L (yv a b m) = (2 : ℂ) • (fE L b a + fE L a b) := by
  rw [Fintype.sum_bool, yv_true_eq₂, yv_false_eq]
  simp only [map_add, map_smul, fE, add_mul, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, I2, mul_neg, neg_mul, neg_neg]
  match_scalars <;> first | ring1 | linear_combination I2 | linear_combination -I2 | linear_combination 2 * I2 | linear_combination -2 * I2
theorem pair_x (a b : Fin N) : ∑ m, L (xv a b (wv m)) * L (xv a b (wv m)) = (-2 : ℂ) • (fE L b a + fE L a b) := by
  rw [Fintype.sum_bool, skewBasis_true_eq, skewBasis_false_eq]
  simp only [map_add, map_sub, map_smul, fE, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, I2]
  match_scalars <;> first | ring1 | linear_combination I2 | linear_combination -I2 | linear_combination 2 * I2 | linear_combination -2 * I2
theorem pair_d (a : Fin N) : L (xv a a (Complex.I / Real.sqrt 2)) * L (xv a a (Complex.I / Real.sqrt 2)) = (-2 : ℂ) • fE L a a := by
  have h3 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by rw [← Complex.ofReal_mul]; simp
  rw [xv_diag_eq_smul_Eu, map_smul, smul_mul_smul_comm, fE]
  congr 1
  linear_combination (Real.sqrt 2 : ℂ) * Real.sqrt 2 * I2 + (-1) * h3
theorem regroup (f : Fin N → Fin N → R) :
    (∑ a, ∑ b, if sg a = 1 ∧ sg b = -1 then f b a + f a b else 0) +
    (∑ a, ∑ b, if a < b ∧ sg a = sg b then f b a + f a b else 0) + ∑ a, f a a = ∑ a, ∑ b, f a b := by
  have s1 : ∀ P : Fin N → Fin N → Prop, ∀ [DecidableRel P], (∑ a, ∑ b, if P a b then f b a + f a b else 0) =
      ∑ a, ∑ b, ((if P b a then f a b else 0) + if P a b then f a b else 0) := fun P _ => by
    simp only [ite_add_zero_eq_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  have s2 : ∑ a, f a a = ∑ a, ∑ b, if a = b then f a b else 0 := by simp
  rw [s1, s1, s2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases un (sg a) with ha | ha <;> rcases un (sg b) with hb | hb <;> rcases lt_trichotomy a b with h | h | h
  all_goals first | (subst h; simp_all [units_int_one_ne_neg_one, units_int_one_ne_neg_one.symm]) | simp [ha, hb, h, h.ne, h.ne', not_lt.2 h.le, units_int_one_ne_neg_one, units_int_one_ne_neg_one.symm]
theorem casimir_indefiniteUnitary_eq : ∑ i, L (Y sg i) * L (Y sg i) - ∑ a, L (X sg a) * L (X sg a) = (2 : ℂ) • ∑ c, ∑ e, fE L c e := by
  have hY : ∑ i, L (Y sg i) * L (Y sg i) = (2 : ℂ) • ∑ a, ∑ b, if sg a = 1 ∧ sg b = -1 then fE L b a + fE L a b else 0 := by
    have := sum_flaggedIndexPair (fun a b => sg a = 1 ∧ sg b = -1) (fun a b m => L (yv a b m) * L (yv a b m))
    simp only [sum_bool_ite_zero, pair_y] at this
    refine this.trans ?_
    simp only [Finset.smul_sum, smul_ite, smul_zero]
  have hX : ∑ a, L (X sg a) * L (X sg a) = (-2 : ℂ) • ((∑ a, ∑ b, if a < b ∧ sg a = sg b then fE L b a + fE L a b else 0) + ∑ a, fE L a a) := by
    rw [Fintype.sum_sum_type, smul_add]
    congr 1
    · have := sum_flaggedIndexPair (fun a b => a < b ∧ sg a = sg b) (fun a b m => L (xv a b (wv m)) * L (xv a b (wv m)))
      simp only [sum_bool_ite_zero, pair_x] at this
      refine this.trans ?_
      simp only [Finset.smul_sum, smul_ite, smul_zero]
    · simp only [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => pair_d L a
  rw [hY, hX, ← regroup sg (fE L)]
  module
end cas
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
