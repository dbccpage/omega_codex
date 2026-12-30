import Gln.ForMathlib.NumberTheory.SphericalFunctions.Symmetrize.Defs

open Finset MvPolynomial Matrix

noncomputable section

namespace Science.SphericalFunctions

variable {A B : Type*} [CommRing A] [CommRing B] {n m : ℕ}

theorem vdm_mul_symmetrize (t : A) (f : MvPolynomial (Fin n) A) :
    vdm A n * symmetrize t f = alt (f * kernel n t) :=
  (vdm_dvd_alt (f * kernel n t)).choose_spec.symm

theorem isSymmetric_of_vdm_mul {P f : MvPolynomial (Fin n) A} (h : vdm A n * P = alt f) :
    P.IsSymmetric := fun σ => isRegular_vdm.left <| by
  have h₁ := congrArg (rename σ) h
  rw [map_mul, rename_vdm, rename_alt, ← h, smul_mul_assoc] at h₁
  exact smul_left_cancel _ h₁

private theorem symmetrize_isSymmetric (t : A) (f : MvPolynomial (Fin n) A) :
    (symmetrize t f).IsSymmetric :=
  isSymmetric_of_vdm_mul (vdm_mul_symmetrize t f)

theorem symmetrize_mul (t : A) {s : MvPolynomial (Fin n) A} (hs : s.IsSymmetric)
    (f : MvPolynomial (Fin n) A) : symmetrize t (s * f) = s * symmetrize t f :=
  isRegular_vdm.left <| by
    simp only [mul_left_comm (vdm A n), vdm_mul_symmetrize, mul_assoc, alt_mul hs]

theorem map_symmetrize (φ : A →+* B) (t : A) (f : MvPolynomial (Fin n) A) :
    map φ (symmetrize t f) = symmetrize (φ t) (map φ f) :=
  isRegular_vdm.left <| by
    simp only [vdm_mul_symmetrize]
    rw [← map_vdm φ, ← map_mul, vdm_mul_symmetrize, map_alt, map_mul, map_kernel]

theorem eval_symmetrize {F : Type*} [Field F] (t : F) (f : MvPolynomial (Fin n) F)
    {x : Fin n → F} (hx : Function.Injective x) :
    eval x (symmetrize t f) = ∑ w : Equiv.Perm (Fin n), eval (x ∘ w) f *
      ∏ i, ∏ j ∈ Ioi i, (x (w i) - t * x (w j)) / (x (w i) - x (w j)) := by
  have h0 : ∏ i, ∏ j ∈ Ioi i, (x i - x j) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (hx.ne (mem_Ioi.1 hj).ne)
  have h := congrArg (eval x) (vdm_mul_symmetrize t f)
  simp only [vdm, alt, kernel, map_mul, map_prod, map_sub, map_sum, eval_X, Units.smul_def,
    map_zsmul, eval_rename, rename_X, rename_C, eval_C] at h
  refine mul_left_cancel₀ h0 (h.trans ?_)
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [prod_div_distrib]
  rw [w.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j => x i - x j) fun i j => by ring]
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> rw [h] <;> simp <;> field_simp

private theorem ordConnected_range_pair {i j : Fin n} (hij : j.val = i.val + 1) :
    (Set.range ![i, j]).OrdConnected := by
  have : Set.range ![i, j] = Set.Icc i j := by
    ext a
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Icc, Fin.ext_iff, Fin.le_def]
    omega
  rw [this]
  exact Set.ordConnected_Icc

theorem exists_kernel_eq (t : A) {ι : Fin m → Fin n} (hι : StrictMono ι)
    (hc : (Set.range ι).OrdConnected) : ∃ k : MvPolynomial (Fin n) A,
      kernel n t = k * rename ι (kernel m t) ∧
      ∀ σ : Equiv.Perm (Fin n), (∀ x ∉ Set.range ι, σ x = x) → rename σ k = k := by
  refine ⟨_, (prod_pairs_split hι fun i j => X i - C t * X j).trans
    (by simp only [kernel, map_prod, map_sub, map_mul, rename_X, rename_C]; rfl),
    fun σ hσ => ?_⟩
  simp only [map_prod, map_sub, map_mul, rename_X, rename_C]
  exact prod_outer_comp hc hσ fun i j => X i - C t * X j

theorem symmetrize_swap (t : A) {i j : Fin n} (hij : j.val = i.val + 1)
    {f : MvPolynomial (Fin n) A} (hf : rename (Equiv.swap i j) f = f) :
    symmetrize t ((X j - C t * X i) * f) = 0 := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  obtain ⟨k, hk, hσ⟩ := exists_kernel_eq t (ι := ![i, j])
    (Fin.strictMono_iff_lt_succ.2 fun a => by fin_cases a; exact hlt) (ordConnected_range_pair hij)
  have hk' := hσ (Equiv.swap i j) fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hx ⟨0, h.symm⟩) fun h => hx ⟨1, h.symm⟩
  apply isRegular_vdm.left
  simp only [vdm_mul_symmetrize, mul_zero]
  refine alt_eq_zero hlt.ne ?_
  have h2 : kernel 2 t = X 0 - C t * X 1 := by
    simp [kernel, Fin.prod_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
      show Ioi (1 : Fin 2) = ∅ by decide]
  simp only [hk, h2, map_mul, map_sub, hf, hk', rename_X, rename_C, cons_val_zero, cons_val_one,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem alt_mul_rename [IsDomain A] [CharZero A] {ι : Fin m → Fin n} (hι : Function.Injective ι)
    {f : MvPolynomial (Fin n) A}
    (hf : ∀ σ : Equiv.Perm (Fin n), (∀ x ∉ Set.range ι, σ x = x) → rename σ f = f)
    {g g' : MvPolynomial (Fin m) A} (h : alt g = alt g') :
    alt (f * rename ι g) = alt (f * rename ι g') := by
  have key (g : MvPolynomial (Fin m) A) :
      alt (f * rename ι (alt g)) = (m.factorial : MvPolynomial (Fin n) A) *
        alt (f * rename ι g) := by
    rw [alt.eq_1 g, map_sum, mul_sum, alt_sum, ← nsmul_eq_mul,
      show m.factorial = #(univ : Finset (Equiv.Perm (Fin m))) by simp [Fintype.card_perm],
      ← sum_const]
    refine sum_congr rfl fun σ _ => ?_
    set σ' := σ.extendDomain (Equiv.ofInjective ι hι)
    have h₁ : rename ι (rename σ g) = rename σ' (rename ι g) := by
      rw [rename_rename, rename_rename]
      congr 2
      funext a
      exact (σ.extendDomain_apply_image (Equiv.ofInjective ι hι) a).symm
    rw [Units.smul_def, map_zsmul, mul_smul_comm, ← Units.smul_def, alt_sign_smul, h₁]
    conv_lhs => rw [← hf σ' fun x hx => σ.extendDomain_apply_not_subtype _ hx]
    rw [← map_mul, alt_rename, Equiv.Perm.sign_extendDomain, smul_smul, Int.units_mul_self,
      one_smul]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero) (by rw [← key, ← key, h])

theorem symmetrize_mul_rename [IsDomain A] [CharZero A] (t : A) {ι : Fin m → Fin n}
    (hι : StrictMono ι) (hc : (Set.range ι).OrdConnected) {f : MvPolynomial (Fin n) A}
    (hf : ∀ σ : Equiv.Perm (Fin n), (∀ x ∉ Set.range ι, σ x = x) → rename σ f = f)
    {g g' : MvPolynomial (Fin m) A} (h : symmetrize t g = symmetrize t g') :
    symmetrize t (f * rename ι g) = symmetrize t (f * rename ι g') := by
  obtain ⟨k, hk, hσ⟩ := exists_kernel_eq t hι hc
  apply isRegular_vdm.left
  simp only [vdm_mul_symmetrize, hk, mul_mul_mul_comm f _ k, ← map_mul]
  refine alt_mul_rename hι.injective (fun σ h => by rw [map_mul, hf σ h, hσ σ h]) ?_
  rw [← vdm_mul_symmetrize, ← vdm_mul_symmetrize, h]

private theorem eval_symmetrize_X_pow_aux {F : Type*} [Field F] (t : F) (s : ℕ)
    {x : Fin (n + 1) → F} (hx : Function.Injective x) :
    eval x (symmetrize t (X 0 ^ s)) =
      ∑ i, x i ^ s * (∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j)) *
        eval (x ∘ i.succAbove) (symmetrize t 1) := by
  rw [eval_symmetrize t _ hx, sum_perm_fix_left 0]
  refine sum_congr rfl fun q _ => ?_
  rw [eval_symmetrize t _ (hx.comp (Fin.succAbove_right_injective (p := q))), mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_pairs_succAbove 0]
  simp only [Fin.not_lt_zero, if_false, insertPerm_same, insertPerm_succAbove, map_pow, eval_X,
    Function.comp_apply, map_one, one_mul, mul_assoc]
  congr 2
  rw [Equiv.prod_comp σ fun i => (x q - t * x (q.succAbove i)) / (x q - x (q.succAbove i)),
    ← compl_singleton, ← Fin.image_succAbove_univ,
    prod_image (Fin.succAbove_right_injective (p := q)).injOn]

private theorem sum_prod_div {F : Type*} [Field F] {t : F} (ht : t ≠ 1) {x : Fin (n + 1) → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    ∑ i, ∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j) = ∑ j ∈ range (n + 1), t ^ j := by
  have hm (y : Fin (n + 1) → F) : (∏ j, (Polynomial.X - Polynomial.C (y j))).Monic ∧
      (∏ j, (Polynomial.X - Polynomial.C (y j))).natDegree = n + 1 :=
    ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _, by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]; simp⟩
  set p : Polynomial F := ∏ j, (Polynomial.X - Polynomial.C (t * x j)) -
    Polynomial.C (t ^ (n + 1)) * ∏ j, (Polynomial.X - Polynomial.C (x j)) with hp
  have hd : p.natDegree ≤ n + 1 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (hm _).2.le ((Polynomial.natDegree_C_mul_le _ _).trans (hm _).2.le))
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [hp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub, ← mul_neg, prod_mul_distrib]
    simp
  have htop : p.coeff (n + 1) = 1 - t ^ (n + 1) := by
    have h₁ (y : Fin (n + 1) → F) :
        (∏ j, (Polynomial.X - Polynomial.C (y j))).coeff (n + 1) = 1 := by
      have := (hm y).1.coeff_natDegree
      rwa [(hm y).2] at this
    rw [hp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, h₁, h₁, mul_one]
  have h := Lagrange.coeff_eq_sum (s := univ) hx.injOn (P := p.divX) (by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, card_univ, Fintype.card_fin]
    exact_mod_cast (by omega))
  rw [card_univ, Fintype.card_fin, Polynomial.coeff_divX, add_tsub_cancel_right, htop] at h
  apply mul_left_cancel₀ (sub_ne_zero.2 ht.symm)
  rw [mul_neg_geom_sum, h, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he := congrArg (Polynomial.eval (x i)) (Polynomial.X_mul_divX_add p)
  rw [hp0, map_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_X] at he
  conv_rhs at he => simp only [hp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_eq_zero (f := fun j => x i - x j) (mem_univ i) (sub_self _), mul_zero, sub_zero,
    ← mul_prod_erase _ _ (mem_univ i)] at he
  rw [prod_div_distrib, ← mul_div_assoc]
  congr 1
  apply mul_left_cancel₀ (h0 i)
  rw [he]
  ring

private theorem eval_symmetrize_one {F : Type*} [Field F] {t : F} (ht : t ≠ 1) {x : Fin n → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    eval x (symmetrize t 1) = qFactorial t n := by
  induction n with
  | zero => simp [eval_symmetrize t _ hx, qFactorial]
  | succ n ih =>
    rw [← pow_zero (X 0), eval_symmetrize_X_pow_aux t 0 hx, qFactorial, prod_range_succ,
      ← sum_prod_div ht hx h0, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ih (hx.comp (Fin.succAbove_right_injective (p := i))) fun _ => h0 _, pow_zero, one_mul,
      mul_comm, qFactorial]

theorem map_qFactorial (φ : A →+* B) (t : A) (k : ℕ) : φ (qFactorial t k) = qFactorial (φ t) k := by
  simp [qFactorial]

theorem symmetrize_one (t : A) :
    symmetrize t (1 : MvPolynomial (Fin n) A) = C (qFactorial t n) := by
  have h : symmetrize (Polynomial.X : Polynomial ℤ) (1 : MvPolynomial (Fin n) _) =
      C (qFactorial Polynomial.X n) := by
    set φ := algebraMap (MvPolynomial (Fin n) (Polynomial ℤ))
      (FractionRing (MvPolynomial (Fin n) (Polynomial ℤ)))
    have hφ : Function.Injective φ := IsFractionRing.injective _ _
    apply hφ
    rw [map_mvPolynomial_eq_eval₂ φ, ← eval_map, map_symmetrize, map_one, eval_symmetrize_one, ← map_qFactorial]
    · rfl
    · rw [← map_one (φ.comp C)]
      exact (hφ.comp (C_injective _ _)).ne fun h => by
        simpa using congrArg (Polynomial.eval 0) h
    · exact hφ.comp X_injective
    · exact fun i => (map_ne_zero_iff _ hφ).2 (X_ne_zero i)
  have h' := congrArg (map (Polynomial.aeval t : Polynomial ℤ →ₐ[ℤ] A).toRingHom) h
  rw [map_symmetrize, map_one, map_C, map_qFactorial] at h'
  simpa using h'

theorem eval_symmetrize_X_pow {F : Type*} [Field F] (t : F) (s : ℕ) {x : Fin (n + 1) → F}
    (hx : Function.Injective x) :
    eval x (symmetrize t (X 0 ^ s)) =
      qFactorial t n * ∑ i, x i ^ s * ∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j) := by
  simp only [eval_symmetrize_X_pow_aux t s hx, symmetrize_one, eval_C, mul_sum, mul_comm]

end Science.SphericalFunctions
