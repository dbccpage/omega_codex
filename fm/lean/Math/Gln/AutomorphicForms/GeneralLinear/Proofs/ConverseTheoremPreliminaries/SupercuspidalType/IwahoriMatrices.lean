import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TypeSubgroup

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem sum_le1 {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_lt_one₂ {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem prod_le1 {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) h

theorem norm_prod_lt_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) (j : ι) (hj : j ∈ s)
    (hj1 : ‖f j‖ < 1) : ‖∏ i ∈ s, f i‖ < 1 := by
  rw [← Finset.mul_prod_erase s f hj, norm_mul]
  calc ‖f j‖ * ‖∏ i ∈ s.erase j, f i‖ ≤ ‖f j‖ * 1 :=
        mul_le_mul_of_nonneg_left (prod_le1 _ _ fun i hi => h i (Finset.mem_of_mem_erase hi)) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hj1

theorem cg_trans {x y z : K} (h1 : ‖x - y‖ < 1) (h2 : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem cg_mul {x y x' y' : K} (h1 : ‖x - y‖ < 1) (h2 : ‖x' - y'‖ < 1) (hx' : ‖x'‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * x' - y * y'‖ < 1 := by
  have : x * x' - y * y' = (x - y) * x' + y * (x' - y') := by ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hx') h1
  · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hy) h2

theorem norm_eq_one {x y : K} (h : ‖x - y‖ < 1) (hy : ‖y‖ = 1) : ‖x‖ = 1 := by
  have h1 : ‖x‖ ≤ 1 := by
    have : x = (x - y) + y := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hy.le)
  refine le_antisymm h1 (not_lt.1 fun hc => ?_)
  have : y = x + -(x - y) := by ring
  have h3 := IsUltrametricDist.norm_add_le_max x (-(x - y))
  rw [← this, norm_neg] at h3
  exact absurd (h3.trans_lt (max_lt hc h)) (by rw [hy]; exact lt_irrefl 1)

theorem prod_cg {ι : Type*} (s : Finset ι) (f g : ι → K) (h : ∀ i ∈ s, ‖f i - g i‖ < 1) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact cg_mul (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
      (prod_le1 _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)) (hg a (Finset.mem_insert_self _ _))

theorem perm_up {m : ℕ} (σ : Equiv.Perm (Fin m)) (hσ : σ ≠ 1) : ∃ i, i < σ i := by
  by_contra hc
  push Not at hc
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
    by_contra h'
    push Not at h'
    exact hσ (Equiv.ext fun i => by simpa using h' i)
  have hlt : ∑ i, ((σ i : Fin m) : ℕ) < ∑ i, ((i : Fin m) : ℕ) :=
    Finset.sum_lt_sum (fun i _ => Fin.le_iff_val_le_val.1 (hc i))
      ⟨j, Finset.mem_univ _, Fin.lt_def.1 (lt_of_le_of_ne (hc j) hj)⟩
  rw [Equiv.sum_comp σ (fun i => ((i : Fin m) : ℕ))] at hlt
  exact lt_irrefl _ hlt

def IsIntegralMatrix₁₄ {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : Prop := ∀ a b, ‖M a b‖ ≤ 1
def Lw {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : Prop := ∀ a b, b < a → ‖M a b‖ < 1

theorem term_le {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (σ : Equiv.Perm (Fin m)) :
    ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem det_le {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : IsIntegralMatrix₁₄ M) : ‖M.det‖ ≤ 1 := by
  rw [det_apply]
  exact sum_le1 _ _ fun σ _ => by rw [term_le]; exact prod_le1 _ _ fun i _ => h _ _

theorem det_cg {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : IsIntegralMatrix₁₄ M) (hl : Lw M) : ‖M.det - ∏ i, M i i‖ < 1 := by
  rw [det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
  have h1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) • ∏ i, M ((1 : Equiv.Perm (Fin m)) i) i = ∏ i, M i i := by simp
  rw [h1, add_sub_cancel_left]
  refine norm_sum_lt_one₂ _ _ fun σ hσ => ?_
  rw [term_le]
  obtain ⟨i, hi⟩ := perm_up σ (Finset.ne_of_mem_erase hσ)
  exact norm_prod_lt_one _ _ (fun j _ => h _ _) i (Finset.mem_univ _) (hl _ _ hi)

theorem isIntegralMatrix_mul {m : ℕ} {y z : Matrix (Fin m) (Fin m) K} (hy : IsIntegralMatrix₁₄ y) (hz : IsIntegralMatrix₁₄ z) : IsIntegralMatrix₁₄ (y * z) := fun a b => by
  rw [mul_apply]
  exact sum_le1 _ _ fun c _ => by rw [norm_mul]; exact mul_le_one₀ (hy _ _) (norm_nonneg _) (hz _ _)

theorem upperTriangularMod_mul {m : ℕ} {y z : Matrix (Fin m) (Fin m) K} (hy : IsIntegralMatrix₁₄ y) (hyl : Lw y) (hz : IsIntegralMatrix₁₄ z) (hzl : Lw z) :
    Lw (y * z) := fun a b hab => by
  rw [mul_apply]
  refine norm_sum_lt_one₂ _ _ fun c _ => ?_
  rw [norm_mul]
  rcases lt_or_ge b c with h | h
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hy _ _)) (hzl _ _ h)
  · exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hz _ _)) (hyl _ _ (lt_of_le_of_lt h hab))

theorem mul_diag {m : ℕ} {y z : Matrix (Fin m) (Fin m) K} (hy : IsIntegralMatrix₁₄ y) (hyl : Lw y) (hz : IsIntegralMatrix₁₄ z) (hzl : Lw z)
    (a : Fin m) : ‖(y * z) a a - y a a * z a a‖ < 1 := by
  rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
  refine norm_sum_lt_one₂ _ _ fun c hc => ?_
  rw [norm_mul]
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h | h
  · exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hz _ _)) (hyl _ _ h)
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hy _ _)) (hzl _ _ h)

theorem integral_updateRow_single {m : ℕ} {y : Matrix (Fin m) (Fin m) K} (hy : IsIntegralMatrix₁₄ y) (a b : Fin m) :
    IsIntegralMatrix₁₄ (y.updateRow b (Pi.single a 1)) := fun i j => by
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hy _ _

theorem isIntegralMatrix_adjugate {m : ℕ} {y : Matrix (Fin m) (Fin m) K} (hy : IsIntegralMatrix₁₄ y) : IsIntegralMatrix₁₄ y.adjugate := fun a b => by
  rw [adjugate_apply]; exact det_le _ (integral_updateRow_single hy a b)

theorem upperTriangularMod_adjugate {m : ℕ} {y : Matrix (Fin m) (Fin m) K} (hy : IsIntegralMatrix₁₄ y) (hyl : Lw y) : Lw y.adjugate := fun a b hab => by
  rw [adjugate_apply]
  have hMl : Lw (y.updateRow b (Pi.single a 1)) := fun i j hij => by
    rw [updateRow_apply]
    split_ifs with hi
    · subst hi; rw [Pi.single_apply, if_neg (ne_of_lt (lt_trans hij hab))]; simp
    · exact hyl _ _ hij
  have h0 : ∏ i, (y.updateRow b (Pi.single a 1)) i i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ b) (by simp [updateRow_self, ne_of_lt hab])
  have := det_cg _ (integral_updateRow_single hy a b) hMl
  rwa [h0, sub_zero] at this

theorem inv_props {m : ℕ} {y z : Matrix (Fin m) (Fin m) K} {u : K} (hu : ‖u‖ = 1) (hy : IsIntegralMatrix₁₄ y) (hyl : Lw y)
    (hyd : ∀ a, ‖y a a - u‖ < 1) (hzy : z * y = 1) (hyz : y * z = 1) :
    ‖y.det‖ = 1 ∧ IsIntegralMatrix₁₄ z ∧ Lw z ∧ ∀ a, ‖z a a - u⁻¹‖ < 1 := by
  have hdet : ‖y.det‖ = 1 := by
    have h1 := det_cg y hy hyl
    have h2 : ‖∏ i, y i i - ∏ _i : Fin m, u‖ < 1 :=
      prod_cg _ _ _ (fun i _ => hyd i) (fun i _ => hy i i) (fun _ _ => hu.le)
    refine norm_eq_one (cg_trans h1 h2) ?_
    rw [norm_prod]; simp [hu]
  have hd0 : y.det ≠ 0 := by intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  have hz : z = y.det⁻¹ • y.adjugate := by
    have h3 : y * (y.det⁻¹ • y.adjugate) = 1 := by
      rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    calc z = z * (y * (y.det⁻¹ • y.adjugate)) := by rw [h3, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hzy, Matrix.one_mul]
  have hig : IsIntegralMatrix₁₄ z := fun a b => by
    rw [hz, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hdet, inv_one, one_mul]; exact isIntegralMatrix_adjugate hy a b
  have hlw : Lw z := fun a b hab => by
    rw [hz, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hdet, inv_one, one_mul]; exact upperTriangularMod_adjugate hy hyl a b hab
  refine ⟨hdet, hig, hlw, fun a => ?_⟩
  have h1 := mul_diag hy hyl hig hlw a
  rw [hyz, one_apply_eq] at h1
  have h2 : ‖y a a * z a a - u * z a a‖ < 1 := cg_mul (hyd a) (by simp) (hig a a) hu.le
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have h4 : z a a - u⁻¹ = -u⁻¹ * (1 - u * z a a) := by linear_combination (-(z a a)) * inv_mul_cancel₀ hu0
  rw [h4, norm_mul, norm_neg, norm_inv, hu, inv_one, one_mul]
  exact cg_trans h1 h2

theorem mul_props {m : ℕ} {y z : Matrix (Fin m) (Fin m) K} {u u' : K} (hu : ‖u‖ = 1) (hy : IsIntegralMatrix₁₄ y) (hyl : Lw y)
    (hyd : ∀ a, ‖y a a - u‖ < 1) (hz : IsIntegralMatrix₁₄ z) (hzl : Lw z) (hzd : ∀ a, ‖z a a - u'‖ < 1) :
    IsIntegralMatrix₁₄ (y * z) ∧ Lw (y * z) ∧ ∀ a, ‖(y * z) a a - u * u'‖ < 1 :=
  ⟨isIntegralMatrix_mul hy hz, upperTriangularMod_mul hy hyl hz hzl, fun a => cg_trans (mul_diag hy hyl hz hzl a) (cg_mul (hyd a) (hzd a) (hz a a) hu.le)⟩

def cj {m : ℕ} (δ : Kˣ) (x : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  fun a b => (δ : K) ^ (a : ℕ) * x a b * ((δ : K) ^ (b : ℕ))⁻¹

theorem diagConj_mul {m : ℕ} (δ : Kˣ) (x y : Matrix (Fin m) (Fin m) K) : cj δ (x * y) = cj δ x * cj δ y := by
  ext a b
  simp only [cj, mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ((δ : K) ^ (c : ℕ)) ≠ 0 := pow_ne_zero _ δ.ne_zero
  linear_combination (-((δ : K) ^ (a : ℕ) * x a c * y c b * ((δ : K) ^ (b : ℕ))⁻¹)) * inv_mul_cancel₀ h

theorem diagConj_one {m : ℕ} (δ : Kˣ) : cj δ (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h
    have h' : ((δ : K) ^ (a : ℕ)) ≠ 0 := pow_ne_zero _ δ.ne_zero
    simp [cj, h']
  · simp [cj, one_apply_ne h]

theorem diagConj_neg {m : ℕ} (δ : Kˣ) (x : Matrix (Fin m) (Fin m) K) : cj δ (-x) = -cj δ x := by
  ext a b; simp [cj]

theorem diagConj_apply_diag {m : ℕ} (δ : Kˣ) (x : Matrix (Fin m) (Fin m) K) (a : Fin m) : cj δ x a a = x a a := by
  have h : ((δ : K) ^ (a : ℕ)) ≠ 0 := pow_ne_zero _ δ.ne_zero
  simp only [cj]
  rw [mul_comm ((δ : K) ^ (a : ℕ)) (x a a), mul_inv_cancel_right₀ h]

theorem det_diagConj {m : ℕ} (δ : Kˣ) (x : Matrix (Fin m) (Fin m) K) : (cj δ x).det = x.det := by
  have hc : cj δ x = diagonal (fun a : Fin m => (δ : K) ^ (a : ℕ)) * x * diagonal (fun a : Fin m => ((δ : K) ^ (a : ℕ))⁻¹) := by
    ext a b; simp [cj, diagonal_mul, mul_diagonal]
  have hP : ∏ a : Fin m, (δ : K) ^ (a : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ δ.ne_zero
  rw [hc, det_mul, det_mul, det_diagonal, det_diagonal, Finset.prod_inv_distrib]
  linear_combination x.det * mul_inv_cancel₀ hP

theorem zp (r : ℝ) (a b : ℕ) : r ^ ((b : ℤ) - a) = 1 / r ^ ((a : ℤ) - b) := by
  rw [one_div, ← _root_.zpow_neg, neg_sub]

theorem norm_conjByDiagonalPowers_apply {m : ℕ} (δ : Kˣ) (x : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    ‖cj δ x a b‖ = ‖x a b‖ * ‖(δ : K)‖ ^ ((a.val : ℤ) - b.val) := by
  have hr : ‖(δ : K)‖ ≠ 0 := norm_ne_zero_iff.2 δ.ne_zero
  simp only [cj, norm_mul, norm_pow, norm_inv]
  rw [zpow_sub₀ hr, zpow_natCast, zpow_natCast]; ring

def MemTypeSubgroup {m : ℕ} (δ : Kˣ) (u : K) (x : GL (Fin m) K) : Prop := ‖u‖ = 1 ∧ ∀ a b : Fin m,
  if a < b then ‖x.val a b‖ ≤ ‖δ.val‖ ^ ((b.val : ℤ) - a.val) else if a = b then ‖x.val a b - u‖ < 1
  else ‖x.val a b‖ < ‖δ.val‖ ^ ((b.val : ℤ) - a.val)

theorem memTypeSubgroup_iff {m : ℕ} (δ : Kˣ) (u : K) (x : GL (Fin m) K) :
    MemTypeSubgroup δ u x ↔ ‖u‖ = 1 ∧ IsIntegralMatrix₁₄ (cj δ x.val) ∧ Lw (cj δ x.val) ∧ ∀ a, ‖cj δ x.val a a - u‖ < 1 := by
  have hr : 0 < ‖(δ : K)‖ := norm_pos_iff.2 δ.ne_zero
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun a b => ?_, fun a b hab => ?_, fun a => ?_⟩
    · have := h a b
      rw [norm_conjByDiagonalPowers_apply]
      rcases lt_trichotomy a b with hab | rfl | hab
      · rw [if_pos hab, zp, le_div_iff₀ (zpow_pos hr _)] at this; exact this
      · rw [if_neg (lt_irrefl _), if_pos rfl] at this
        rw [sub_self, zpow_zero, mul_one]; exact (norm_eq_one this hu).le
      · rw [if_neg (not_lt.2 hab.le), if_neg (ne_of_gt hab), zp, lt_div_iff₀ (zpow_pos hr _)] at this
        exact this.le
    · have := h a b
      rw [if_neg (not_lt.2 hab.le), if_neg (ne_of_gt hab), zp, lt_div_iff₀ (zpow_pos hr _)] at this
      rw [norm_conjByDiagonalPowers_apply]; exact this
    · have := h a a
      rw [if_neg (lt_irrefl _), if_pos rfl] at this
      rw [diagConj_apply_diag]; exact this
  · rintro ⟨hu, hi, hl, hd⟩
    refine ⟨hu, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [if_pos hab, zp, le_div_iff₀ (zpow_pos hr _), ← norm_conjByDiagonalPowers_apply]; exact hi a b
    · rw [if_neg (lt_irrefl _), if_pos rfl, ← diagConj_apply_diag δ x.val a]; exact hd a
    · rw [if_neg (not_lt.2 hab.le), if_neg (ne_of_gt hab), zp, lt_div_iff₀ (zpow_pos hr _), ← norm_conjByDiagonalPowers_apply]
      exact hl a b hab

theorem isIntegralMatrix_one₄ {m : ℕ} : IsIntegralMatrix₁₄ (1 : Matrix (Fin m) (Fin m) K) := fun a b => by
  by_cases h : a = b
  · subst h; simp
  · simp [one_apply_ne h]

theorem upperTriangularMod_one {m : ℕ} : Lw (1 : Matrix (Fin m) (Fin m) K) := fun a b hab => by
  simp [one_apply_ne (ne_of_gt hab)]

theorem pure_main (m : ℕ) (δ : Kˣ) : MemTypeSubgroup δ 1 (1 : GL (Fin m) K) ∧ MemTypeSubgroup δ (-1) (-1 : GL (Fin m) K) ∧
    ∀ u (x : GL (Fin m) K), MemTypeSubgroup δ u x → ‖x.val.det‖ = 1 ∧ MemTypeSubgroup δ u⁻¹ x⁻¹ ∧
      ∀ u' y, MemTypeSubgroup δ u' y → MemTypeSubgroup δ (u * u') (x * y) := by
  refine ⟨?_, ?_, fun u x hx => ?_⟩
  · rw [memTypeSubgroup_iff, Units.val_one, diagConj_one]
    exact ⟨norm_one, isIntegralMatrix_one₄, upperTriangularMod_one, fun a => by simp⟩
  · rw [memTypeSubgroup_iff, Units.val_neg, Units.val_one, diagConj_neg, diagConj_one]
    refine ⟨by simp, fun a b => ?_, fun a b hab => ?_, fun a => by simp⟩
    · rw [neg_apply, norm_neg]; exact isIntegralMatrix_one₄ a b
    · rw [neg_apply, norm_neg]; exact upperTriangularMod_one a b hab
  obtain ⟨hu, hi, hl, hd⟩ := (memTypeSubgroup_iff δ u x).1 hx
  have hzy : cj δ (x⁻¹).val * cj δ x.val = 1 := by rw [← diagConj_mul, Units.inv_mul, diagConj_one]
  have hyz : cj δ x.val * cj δ (x⁻¹).val = 1 := by rw [← diagConj_mul, Units.mul_inv, diagConj_one]
  obtain ⟨hdet, hzi, hzl, hzd⟩ := inv_props hu hi hl hd hzy hyz
  refine ⟨by rw [← det_diagConj δ]; exact hdet, (memTypeSubgroup_iff δ u⁻¹ x⁻¹).2 ⟨by rw [norm_inv, hu, inv_one], hzi, hzl, hzd⟩,
    fun u' y hy => ?_⟩
  obtain ⟨hu', hi', hl', hd'⟩ := (memTypeSubgroup_iff δ u' y).1 hy
  obtain ⟨h1, h2, h3⟩ := mul_props hu hi hl hd hi' hl' hd'
  refine (memTypeSubgroup_iff δ (u * u') (x * y)).2 ⟨by rw [norm_mul, hu, hu', one_mul], ?_, ?_, ?_⟩ <;>
    rw [Units.val_mul, diagConj_mul] <;> assumption

end

end GeneralLinearForms.Proofs₂.TypeSubgroup
