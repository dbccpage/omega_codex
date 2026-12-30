import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.ColumnIntegralInduction
open ArtinGalois.GlobalWhittakerIntegral ArtinGalois.F3G

section Alg
variable {n : ℕ} {R : Type} [CommRing R]

theorem colX_apply (j : Fin n) (x : {i : Fin n // i < j} → R) (a b : Fin n) :
    strictUpperColumn j x a b = if h : a < j ∧ b = j then x ⟨a, h.1⟩ else 0 := rfl

theorem colX_apply_eq_zero (j : Fin n) (x : {i : Fin n // i < j} → R) {a b : Fin n} (h : ¬(a < j ∧ b = j)) :
    strictUpperColumn j x a b = 0 := by rw [colX_apply, dif_neg h]

theorem colX_add (j : Fin n) (x y : {i : Fin n // i < j} → R) : strictUpperColumn j (x + y) = strictUpperColumn j x + strictUpperColumn j y := by
  ext a b
  by_cases h : a < j ∧ b = j <;> simp [colX_apply, h]

theorem colM_val (j : Fin n) (x : {i : Fin n // i < j} → R) :
    (columnUnipotent j x).val = 1 + strictUpperColumn j x := rfl

theorem colM_add (j : Fin n) (x y : {i : Fin n // i < j} → R) : columnUnipotent j (x + y) = columnUnipotent j x * columnUnipotent j y := by
  apply Units.ext
  simp only [Units.val_mul, colM_val, colX_add, add_mul, one_mul, mul_add, mul_one, strictUpperColumn_mul]
  abel

theorem colM_zero (j : Fin n) : columnUnipotent j (0 : {i : Fin n // i < j} → R) = 1 := by
  apply Units.ext
  ext a b
  simp [colM_val, colX_apply]

theorem colM_map {S : Type} [CommRing S] (f : R →+* S) (j : Fin n) (x : {i : Fin n // i < j} → R) :
    GeneralLinearGroup.map f (columnUnipotent j x) = columnUnipotent j (fun i => f (x i)) := by
  apply Units.ext
  ext a b
  by_cases h' : a = b
  · subst h'
    by_cases h : a < j ∧ a = j <;>
      simp [GeneralLinearGroup.map, colM_val, colX_apply, Matrix.one_apply, h]
  · by_cases h : a < j ∧ b = j <;>
      simp [GeneralLinearGroup.map, colM_val, colX_apply, Matrix.one_apply, h, h']

def Low (j : Fin n) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ a b, b < j → M a b = if a = b then 1 else 0

theorem mul_colX_of_low {j : Fin n} {M : Matrix (Fin n) (Fin n) R} (h : Low j M) (x : {i : Fin n // i < j} → R) :
    M * strictUpperColumn j x = strictUpperColumn j x := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · by_cases ha : a < j
    · rw [h a a ha, if_pos rfl, one_mul]
    · rw [colX_apply_eq_zero j x (fun hh => ha hh.1), mul_zero]
  · intro c _ hc
    by_cases hcj : c < j
    · rw [h a c hcj, if_neg (fun e => hc e.symm), zero_mul]
    · rw [colX_apply_eq_zero j x (fun hh => hcj hh.1), mul_zero]
  · simp

theorem colX_mul_apply (j : Fin n) (x : {i : Fin n // i < j} → R) (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (strictUpperColumn j x * M) a b = if h : a < j then x ⟨a, h⟩ * M j b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases ha : a < j <;> simp [colX_apply, ha]
  · intro c _ hc
    simp [colX_apply, hc]
  · simp

theorem colX_mul_colX_eq_zero_of_lt {i j : Fin n} (hij : i < j) (y : {a : Fin n // a < j} → R) (x : {a : Fin n // a < i} → R) :
    strictUpperColumn j y * strictUpperColumn i x = 0 := by
  ext a b
  rw [colX_mul_apply, Matrix.zero_apply]
  by_cases ha : a < j
  · rw [dif_pos ha, colX_apply_eq_zero i x (fun hh => lt_asymm hij hh.1), mul_zero]
  · rw [dif_neg ha]

def sh {i j : Fin n} (hij : i < j) (q : {a : Fin n // a < i} → R) (a : {a : Fin n // a < j})
    (x : {a : Fin n // a < j} → R) : R :=
  if h : a.1 < i then -(q ⟨a.1, h⟩ * x ⟨i, hij⟩) else 0

theorem colM_mul_colM_of_lt {i j : Fin n} (hij : i < j) (q : {a : Fin n // a < i} → R) (x : {a : Fin n // a < j} → R) :
    columnUnipotent j x * columnUnipotent i q = columnUnipotent i q * columnUnipotent j (x + fun a => sh hij q a x) := by
  apply Units.ext
  simp only [Units.val_mul, colM_val, colX_add, add_mul, one_mul, mul_add, mul_one, colX_mul_colX_eq_zero_of_lt hij]
  have e1 : strictUpperColumn j (fun a => sh hij q a x) = - (strictUpperColumn i q * strictUpperColumn j x) := by
    ext a b
    rw [Matrix.neg_apply, colX_mul_apply, colX_apply, colX_apply]
    by_cases hb : b = j
    · by_cases ha : a < i
      · simp [hb, ha, hij, lt_trans ha hij, sh]
      · by_cases haj : a < j <;> simp [hb, ha, haj, sh]
    · simp [hb]
  have e2 : strictUpperColumn i q * strictUpperColumn j (fun a => sh hij q a x) = 0 := by
    ext a b
    rw [colX_mul_apply, Matrix.zero_apply]
    by_cases ha : a < i
    · rw [dif_pos ha, colX_apply]
      by_cases hb : b = j <;> simp [hb, hij, sh]
    · rw [dif_neg ha]
  rw [e2, e1]
  abel

def sd (M : Matrix (Fin n) (Fin n) R) : R := ∑ i, ∑ j, if i.val + 1 = j.val then M i j else 0

theorem supS_eq_sd (u : GL (Fin n) R) : superdiagonalSum₄ u = sd u.val := rfl

theorem sd_add (M N : Matrix (Fin n) (Fin n) R) : sd (M + N) = sd M + sd N := by
  simp only [sd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem sd_colX (j : Fin n) (h : 0 < j.val) (c : {i : Fin n // i < j} → R) :
    sd (strictUpperColumn j c) = c ⟨⟨j.val - 1, by omega⟩, Fin.lt_def.2 (by simp; omega)⟩ := by
  rw [sd, Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin n)]
  · rw [Finset.sum_eq_single j]
    · rw [if_pos (by simp; omega), colX_apply, dif_pos ⟨Fin.lt_def.2 (by simp; omega), rfl⟩]
    · intro b _ hb
      simp [colX_apply, hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    intro hab
    refine colX_apply_eq_zero j c fun hh => ha (Fin.ext ?_)
    have := hh.2
    subst this
    simp; omega
  · simp

theorem split_col {m : ℕ} {j : Fin n} (hj : j.val + m + 1 = n) {u : GL (Fin n) R} (hu : IsUpperUnitriangular₂ u)
    (hid : ∀ a b : Fin n, b.val + (m + 1) < n → u.val a b = if a = b then 1 else 0) :
    ∃ (u' : GL (Fin n) R) (c : {i : Fin n // i < j} → R), u = u' * columnUnipotent j c ∧ IsUpperUnitriangular₂ u' ∧
      (∀ a b : Fin n, b.val + m < n → u'.val a b = if a = b then 1 else 0) ∧
      u.val = u'.val + strictUpperColumn j c := by
  have low : Low j u.val := fun a b hb => hid a b (by have := Fin.lt_def.1 hb; omega)
  let c : {i : Fin n // i < j} → R := fun i => u.val i.1 j
  have hv : (u * columnUnipotent j (-c)).val = u.val - strictUpperColumn j c := by
    have hn : strictUpperColumn j (-c) = - strictUpperColumn j c := by
      ext a b
      by_cases h : a < j ∧ b = j <;> simp [colX_apply, h]
    rw [Units.val_mul, colM_val, mul_add, mul_one, mul_colX_of_low low, hn, sub_eq_add_neg]
  refine ⟨u * columnUnipotent j (-c), c, ?_, ⟨?_, ?_⟩, ?_, by rw [hv]; abel⟩
  · rw [mul_assoc, ← colM_add, neg_add_cancel, colM_zero, mul_one]
  · intro a b hab
    rw [hv, Matrix.sub_apply, hu.1 hab, colX_apply_eq_zero j c, sub_zero]
    rintro ⟨ha, rfl⟩
    exact lt_asymm ha hab
  · intro a
    rw [hv, Matrix.sub_apply, hu.2 a, colX_apply_eq_zero j c, sub_zero]
    rintro ⟨ha, rfl⟩
    exact lt_irrefl _ ha
  · intro a b hb
    rw [hv, Matrix.sub_apply]
    by_cases hbj : b = j
    · subst hbj
      rcases lt_trichotomy a b with ha | ha | ha
      · rw [colX_apply, dif_pos ⟨ha, rfl⟩, if_neg ha.ne, sub_self]
      · subst ha
        rw [colX_apply_eq_zero _ c (fun hh => lt_irrefl _ hh.1), sub_zero, hu.2, if_pos rfl]
      · rw [colX_apply_eq_zero _ c (fun hh => lt_asymm ha hh.1), sub_zero, hu.1 ha, if_neg ha.ne']
    · rw [colX_apply_eq_zero j c (fun hh => hbj hh.2), sub_zero, hid a b]
      have : b.val ≠ j.val := fun e => hbj (Fin.ext e)
      omega

theorem conj_col {m : ℕ} {j : Fin n} (hj : j.val + m + 1 = n) {u : GL (Fin n) R} (hu : IsUpperUnitriangular₂ u)
    (hid : ∀ a b : Fin n, b.val + m < n → u.val a b = if a = b then 1 else 0)
    (x : {i : Fin n // i < j} → R) :
    ∃ u'' : GL (Fin n) R, columnUnipotent j x * u = u'' * columnUnipotent j x ∧ IsUpperUnitriangular₂ u'' ∧
      (∀ a b : Fin n, b.val + m < n → u''.val a b = if a = b then 1 else 0) ∧ superdiagonalSum₄ u'' = superdiagonalSum₄ u := by
  have low : Low j u.val := fun a b hb => hid a b (by have := Fin.lt_def.1 hb; omega)
  let D : Matrix (Fin n) (Fin n) R := strictUpperColumn j x * (u.val - 1)
  have hv : (columnUnipotent j x * u * (columnUnipotent j x)⁻¹).val = u.val + D := by
    have hi : ((columnUnipotent j x)⁻¹ : GL (Fin n) R).val = 1 - strictUpperColumn j x := rfl
    simp only [D, Units.val_mul, colM_val, hi, add_mul, one_mul, mul_sub, mul_one, mul_assoc, mul_colX_of_low low, strictUpperColumn_mul]
    abel
  have hD : ∀ a b : Fin n, (j ≤ a ∨ b ≤ j) → D a b = 0 := by
    intro a b hab
    simp only [D, colX_mul_apply]
    by_cases ha : a < j
    · have hb : b ≤ j := hab.resolve_left (not_le.2 ha)
      rw [dif_pos ha, Matrix.sub_apply, hid j b (by have := Fin.le_def.1 hb; omega), Matrix.one_apply, sub_self, mul_zero]
    · rw [dif_neg ha]
  refine ⟨columnUnipotent j x * u * (columnUnipotent j x)⁻¹, by rw [inv_mul_cancel_right], ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    rw [hv, Matrix.add_apply, hu.1 hab, hD a b, add_zero]
    by_cases ha : a < j
    · exact Or.inr (le_of_lt (lt_trans hab ha))
    · exact Or.inl (not_lt.1 ha)
  · intro a
    rw [hv, Matrix.add_apply, hu.2 a, hD a a (le_total j a), add_zero]
  · intro a b hb
    rw [hv, Matrix.add_apply, hid a b hb, hD a b (Or.inr (Fin.le_def.2 (by omega))), add_zero]
  · rw [supS_eq_sd, supS_eq_sd, hv, sd_add]
    have : sd D = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right_iff]
      intro hab
      refine hD a b ?_
      rcases lt_or_ge a.val j.val with ha | ha
      · exact Or.inr (Fin.le_def.2 (by omega))
      · exact Or.inl (Fin.le_def.2 ha)
    rw [this, add_zero]

end Alg
end ArtinGaloisProofs.ColumnIntegralInduction
