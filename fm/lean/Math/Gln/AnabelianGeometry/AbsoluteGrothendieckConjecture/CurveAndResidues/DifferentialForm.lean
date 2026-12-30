import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.ConjugatePoints

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem lag_key {H : Type*} [Field H] (P : Polynomial H) (N : ℕ) (hN : P.natDegree < N)
    (a b : H) :
    (b - a) * ∑ m ∈ Finset.range N, P.coeff m * ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i) =
      P.eval b - P.eval a := by
  rw [Polynomial.eval_eq_sum_range' hN, Polynomial.eval_eq_sum_range' hN,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

theorem divided_difference_diag_eq_eval_derivative {H : Type*} [Field H] (P : Polynomial H) (n0 : ℕ) (hN : P.natDegree ≤ n0)
    (a : H) :
    ∑ m ∈ Finset.range (n0 + 1), P.coeff m * ∑ i ∈ Finset.range m, a ^ i * a ^ (m - 1 - i) =
      (Polynomial.derivative P).eval a := by
  have hd : (Polynomial.derivative P).natDegree < n0 + 1 := by
    have := Polynomial.natDegree_derivative_le P
    omega
  rw [Polynomial.eval_eq_sum_range' hd]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ]
  have hc : P.coeff (n0 + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [Polynomial.coeff_derivative, hc, zero_mul, add_zero, Finset.range_zero,
    Finset.sum_empty, mul_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ∀ i ∈ Finset.range (n + 1), a ^ i * a ^ (n + 1 - 1 - i) = a ^ n := by
    intro i hi
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem lagrange_weight_eq_div_of_power_sums_mem {H : Type*} [Field H] {R : Type*} [Field R] (ι : R →+* H) {Y : Type*}
    [Fintype Y] [DecidableEq Y] (v : Y → H) (hv : Function.Injective v) (M : Y → H)
    (hP : ∀ i, (∏ y, (Polynomial.X - Polynomial.C (v y))).coeff i ∈ ι.fieldRange)
    (hs : ∀ n : ℕ, ∑ y, M y * v y ^ n ∈ ι.fieldRange) :
    ∃ A B : Polynomial R, ∀ y, (B.map ι).eval (v y) ≠ 0 ∧
      M y = (A.map ι).eval (v y) / (B.map ι).eval (v y) := by
  classical
  set P := ∏ y, (Polynomial.X - Polynomial.C (v y)) with hPdef
  have hPl : P ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact RingHom.mem_fieldRange.mp (hP i)
  obtain ⟨PR, hPR⟩ := (Polynomial.lifts_iff_set_range _).mp hPl
  choose s hsr using fun n => RingHom.mem_fieldRange.mp (hs n)
  set n0 := PR.natDegree with hn0
  have hdeg : P.natDegree ≤ n0 := by
    rw [← hPR]
    exact Polynomial.natDegree_map_le
  let AR : Polynomial R := ∑ m ∈ Finset.range (n0 + 1), ∑ i ∈ Finset.range m,
      Polynomial.C (PR.coeff m * s (m - 1 - i)) * Polynomial.X ^ i
  let L : H → H → H := fun a b =>
    ∑ m ∈ Finset.range (n0 + 1), P.coeff m * ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i)
  have hA : ∀ b, (AR.map ι).eval b = ∑ y, M y * L (v y) b := by
    intro b
    simp only [AR, L, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, hsr, ← hPR,
      Polynomial.coeff_map, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext m; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun y _ => ?_
    ring
  have hroot : ∀ y, P.eval (v y) = 0 := by
    intro y
    rw [hPdef, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp)
  have hsep : P.Separable := Polynomial.separable_prod_X_sub_C_iff.mpr hv
  have hB : ∀ y, ((Polynomial.derivative PR).map ι).eval (v y) ≠ 0 := by
    intro y
    rw [← Polynomial.derivative_map, hPR]
    exact hsep.eval₂_derivative_ne_zero (RingHom.id H) (hroot y)
  refine ⟨AR, Polynomial.derivative PR, fun y => ⟨hB y, ?_⟩⟩
  have hoff : ∀ y', y' ≠ y → L (v y') (v y) = 0 := by
    intro y' hy'
    have e := lag_key P (n0 + 1) (by omega) (v y') (v y)
    rw [hroot, hroot, sub_self] at e
    have hne : v y - v y' ≠ 0 := sub_ne_zero.mpr fun e' => hy' (hv e').symm
    exact (mul_eq_zero.mp e).resolve_left hne
  have hsum : (AR.map ι).eval (v y) = M y * L (v y) (v y) := by
    rw [hA]
    exact Finset.sum_eq_single y (fun y' _ hy' => by rw [hoff y' hy', mul_zero])
      (fun hy => absurd (Finset.mem_univ y) hy)
  have hdiag : L (v y) (v y) = ((Polynomial.derivative PR).map ι).eval (v y) := by
    rw [← Polynomial.derivative_map, hPR]
    exact divided_difference_diag_eq_eval_derivative P n0 hdeg (v y)
  rw [hsum, hdiag]
  field_simp [hB y]

theorem exists_uniform_ratFunc_multiplier (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) :
    ∃ A B : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d), ∀ y,
      eval₂ (ratFuncToExtension K d HH) (u y) B ≠ 0 ∧
        M y = eval₂ (ratFuncToExtension K d HH) (u y) A / eval₂ (ratFuncToExtension K d HH) (u y) B := by
  classical
  have h7 := isMomentData_of_isHyperplaneMomentData h
  have hinj := h.2.1
  have hM0 := h.2.2.2.2.1
  let G : MvPolynomial (Fin (d + 1)) HH :=
    ∏ p ∈ (Finset.univ : Finset (Y × Y)).filter (fun p => p.1 ≠ p.2),
      ∑ j, MvPolynomial.X j * MvPolynomial.C (u p.1 j - u p.2 j)
  have hG : G ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    obtain ⟨j, hj⟩ : ∃ j, u p.1 j ≠ u p.2 j := by
      by_contra hc
      push Not at hc
      exact hp' (hinj (funext hc))
    intro h0
    have h1 := congrArg (MvPolynomial.eval (Pi.single j 1)) h0
    exact hj (sub_eq_zero.mp (by simpa [Pi.single_apply] using h1))
  obtain ⟨w, hw⟩ := exists_eval_comp_ne_zero_of_infinite (constantsToExtension K d HH) G hG
  set v : Y → HH := fun y' => ∑ j, constantsToExtension K d HH (w j) * u y' j with hv
  have hvinj : Function.Injective v := by
    intro y1 y2 h12
    by_contra hne
    apply hw
    show MvPolynomial.eval _ (∏ p ∈ _, _) = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (i := (y1, y2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) ?_
    have e : ∑ j, constantsToExtension K d HH (w j) * (u y1 j - u y2 j) = v y1 - v y2 := by
      simp only [hv, mul_sub, Finset.sum_sub_distrib]
    simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Function.comp_apply]
    rw [e, h12, sub_self]
  have hs : ∀ n : ℕ, ∑ y', M y' * v y' ^ n ∈ (ratFuncToExtension K d HH).fieldRange := by
    intro n
    let μR : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d) :=
      (∑ j, MvPolynomial.C (algebraMap K _ (w j)) * MvPolynomial.X j) ^ n
    obtain ⟨r, hr⟩ := gaussCompletionMoments_lemma2 hK D' u M x h7 (MvPolynomial.map (toGaussCompletion K d) μR)
      (fun m => ⟨_, (MvPolynomial.coeff_map _ _ _).symm⟩)
    have e : ∀ y', MvPolynomial.eval₂ (algebraMap _ HH) (u y') (MvPolynomial.map (toGaussCompletion K d) μR)
        = v y' ^ n := by
      intro y'
      rw [MvPolynomial.eval₂_map]
      simp only [μR, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hv]
      rfl
    simp only [e] at hr
    rw [hr]
    exact RingHom.mem_fieldRange_self _ _
  have hP := kronecker_coeff_prod_X_sub_C_mem_of_power_sums_mem (ratFuncToExtension K d HH).fieldRange v hvinj M hM0 hs
  obtain ⟨AR, BR, hAB⟩ := lagrange_weight_eq_div_of_power_sums_mem (ratFuncToExtension K d HH) v hvinj M hP hs
  let wR : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d) :=
    ∑ j, MvPolynomial.C (algebraMap K _ (w j)) * MvPolynomial.X j
  have hev : ∀ (q : Polynomial (MvRationalFunctionField K d)) (y : Y),
      eval₂ (ratFuncToExtension K d HH) (u y) (q.eval₂ MvPolynomial.C wR) =
        (q.map (ratFuncToExtension K d HH)).eval (v y) := by
    intro q y
    have e1 : (MvPolynomial.eval₂Hom (ratFuncToExtension K d HH) (u y)).comp MvPolynomial.C =
        ratFuncToExtension K d HH := MvPolynomial.eval₂Hom_comp_C _ _
    have e2 : MvPolynomial.eval₂Hom (ratFuncToExtension K d HH) (u y) wR = v y := by
      simp only [wR, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', hv]
      rfl
    rw [← MvPolynomial.coe_eval₂Hom, Polynomial.hom_eval₂, e1, e2, Polynomial.eval_map]
  refine ⟨AR.eval₂ MvPolynomial.C wR, BR.eval₂ MvPolynomial.C wR, fun y => ?_⟩
  rw [hev, hev]
  exact hAB y

theorem weight_mem_varPointField (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) :
    M y ∈ thetaPointCoordSubfield K d HH u y :=
  gaussCompletionMoments_lemma1 hK D' u M x (isMomentData_of_isHyperplaneMomentData h) y

theorem conj_multiplier_eq (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y y' : Y)
    (σ : thetaPointCoordSubfield K d HH u y →+* HH)
    (hσι : ∀ r, σ ⟨ratFuncToExtension K d HH r, ι_mem_Ω y r⟩ = ratFuncToExtension K d HH r)
    (hσu : ∀ j, σ ⟨u y j, u_mem_Ω y j⟩ = u y' j) :
    σ ⟨M y, weight_mem_varPointField hK h y⟩ = M y' := by
  obtain ⟨A, B, hAB⟩ := exists_uniform_ratFunc_multiplier hK h
  let ιΩ : MvRationalFunctionField K d →+* thetaPointCoordSubfield K d HH u y := (ratFuncToExtension K d HH).codRestrict (thetaPointCoordSubfield K d HH u y) (ι_mem_Ω y)
  let φ : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d) →+* thetaPointCoordSubfield K d HH u y :=
    MvPolynomial.eval₂Hom ιΩ (fun j => ⟨u y j, u_mem_Ω y j⟩)
  have hφ : ∀ C, (φ C : HH) = eval₂ (ratFuncToExtension K d HH) (u y) C := by
    have e : (thetaPointCoordSubfield K d HH u y).subtype.comp φ = MvPolynomial.eval₂Hom (ratFuncToExtension K d HH) (u y) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · simp [φ, ιΩ]
      · simp [φ]
    intro C
    exact RingHom.congr_fun e C
  have hσφ : ∀ C, σ (φ C) = eval₂ (ratFuncToExtension K d HH) (u y') C := by
    have e : σ.comp φ = MvPolynomial.eval₂Hom (ratFuncToExtension K d HH) (u y') := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        exact hσι r
      · simp only [φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        exact hσu j
    intro C
    exact RingHom.congr_fun e C
  have hMy : (⟨M y, weight_mem_varPointField hK h y⟩ : thetaPointCoordSubfield K d HH u y) = φ A / φ B := by
    apply Subtype.ext
    rw [Subfield.coe_div, hφ, hφ]
    exact (hAB y).2
  rw [hMy, map_div₀, hσφ, hσφ]
  exact ((hAB y').2).symm

theorem D'0_ne (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) : ∃ k, D' 0 (u y k) ≠ 0 := by
  by_contra hc
  push Not at hc
  have e := congrArg (D' 0) (h.2.2.2.2.2.2.2.2.2.2 y)
  rw [map_sum, map_zero] at e
  have hθ : ∀ j, D' 0 (extensionVar K d HH j) = if j = 0 then 1 else 0 := by
    intro j
    rw [extensionVar, h.1, gaussCompletionPderiv_th]
    split_ifs <;> simp
  simp only [Derivation.leibniz, hc, hθ, smul_eq_mul, mul_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  exact h.2.2.2.1 y 0 e

theorem weight_mul_coord_eq_div_mul_deriv (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (k : Fin (d + 1))
    (hk : D' 0 (u y k) ≠ 0) (i : Fin (d + 1)) :
    M y * u y i = M y / D' 0 (u y k) * D' i (u y k) := by
  have e := h.2.2.2.2.2.2.2.1 y i k 0
  rw [h.2.2.1 y, mul_one] at e
  rw [e]
  field_simp

theorem hyperplaneDerivation_h (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (k : Fin (d + 1))
    (hk : D' 0 (u y k) ≠ 0) (l : Fin d) : hyperplaneDerivation D' (u y) l (M y / D' 0 (u y k)) = 0 := by
  have hd : ∀ i, D' i (u y k) = D' 0 (u y k) * u y i := fun i => by
    have e := h.2.2.2.2.2.2.2.1 y i k 0
    rwa [h.2.2.1 y, mul_one] at e
  set h0 := M y / D' 0 (u y k) with hh0
  have hM : M y = h0 * D' 0 (u y k) := by rw [hh0]; field_simp
  have key : ∀ i, D' i h0 = u y i * D' 0 h0 := fun i => by
    have c := h.2.2.2.2.2.2.1 y i 0
    rw [h.2.2.1 y, mul_one] at c
    have e1 : M y * u y i = h0 * D' i (u y k) := by rw [hM, hd i]; ring
    rw [e1, hM, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, D'_comm h i 0, hd i] at c
    have c2 : D' 0 (u y k) * (D' i h0 - u y i * D' 0 h0) = 0 := by linear_combination c
    rcases mul_eq_zero.mp c2 with c3 | c3
    · exact absurd c3 hk
    · linear_combination c3
  rw [hyperplaneDerivation_apply, key l.succ]
  ring

theorem weight_div_deriv_mem_pointCoordSubfield (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (k : Fin (d + 1))
    (hk : D' 0 (u y k) ≠ 0) : M y / D' 0 (u y k) ∈ pointCoordSubfield K d HH u y := by
  apply mem_pointCoordSubfield_of_hyperplaneDerivation_eq_zero hK h y
  · exact div_mem (weight_mem_varPointField hK h y)
      (D'_mem hK h y 0 _ (u_mem_Ω y k))
  · exact fun l => hyperplaneDerivation_h h y k hk l

theorem exists_eq_eval2_div_of_mem_pointCoordSubfield (y : Y) (z : HH) (hz : z ∈ pointCoordSubfield K d HH u y) :
    ∃ H G : MvPolynomial (Fin (d + 1)) K, eval₂ (extensionConstHom K d HH) (u y) G ≠ 0 ∧
      z = eval₂ (extensionConstHom K d HH) (u y) H / eval₂ (extensionConstHom K d HH) (u y) G := by
  have hR : Subring.closure (Set.range (extensionConstHom K d HH) ∪ Set.range (u y)) ≤
      (eval₂Hom (extensionConstHom K d HH) (u y)).range := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨C c, by simp⟩
    · exact ⟨X j, by simp⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (Subfield.mem_closure_iff).mp hz
  obtain ⟨A, rfl⟩ := hR ha
  obtain ⟨B, rfl⟩ := hR hb
  by_cases hB : eval₂Hom (extensionConstHom K d HH) (u y) B = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hB, div_zero]; simp
  · exact ⟨A, B, hB, rfl⟩

theorem exists_ringHom_map_point_to_point (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y y' : Y)
    (hs : sameZariskiComponent K d HH u y y') :
    ∃ σ : thetaPointCoordSubfield K d HH u y →+* HH,
      (∀ r, σ ⟨ratFuncToExtension K d HH r, ι_mem_Ω y r⟩ = ratFuncToExtension K d HH r) ∧
      ∀ j, σ ⟨u y j, u_mem_Ω y j⟩ = u y' j := by
  have hid : (algebraMap HH HH).comp (extensionConstHom K d HH) = extensionConstHom K d HH := by
    rw [Algebra.algebraMap_self, RingHom.id_comp]
  have hθ : ∑ j, algebraMap HH HH (extensionVar K d HH j) * u y' j = 0 := by
    simpa [Algebra.algebraMap_self] using h.2.2.2.2.2.2.2.2.2.2 y'
  obtain ⟨σ, hσι, hσu⟩ := exists_ringHom_map_point_to_hyperplane_point hK h y (u y') (h.2.2.1 y') hθ (fun P => by rw [hid]; exact hs P)
  exact ⟨σ, fun r => by rw [hσι r, Algebra.algebraMap_self, RingHom.id_apply], hσu⟩

theorem exists_multiplier_form_eq_mul_deriv (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) :
    ∃ H G V W : MvPolynomial (Fin (d + 1)) K, ∀ y', sameZariskiComponent K d HH u y y' →
      eval₂ (extensionConstHom K d HH) (u y') G ≠ 0 ∧ eval₂ (extensionConstHom K d HH) (u y') W ≠ 0 ∧
      ∀ i, M y' * u y' i =
        eval₂ (extensionConstHom K d HH) (u y') H / eval₂ (extensionConstHom K d HH) (u y') G *
          D' i (eval₂ (extensionConstHom K d HH) (u y') V / eval₂ (extensionConstHom K d HH) (u y') W) := by
  obtain ⟨k, hk⟩ := D'0_ne h y
  obtain ⟨H, G, hG, hHG⟩ := exists_eq_eval2_div_of_mem_pointCoordSubfield y _ (weight_div_deriv_mem_pointCoordSubfield hK h y k hk)
  refine ⟨H, G, X k, 1, fun y' hs => ?_⟩
  obtain ⟨σ, hσι, hσu⟩ := exists_ringHom_map_point_to_point hK h y y' hs
  let κΩ : K →+* (thetaPointCoordSubfield K d HH u y) := (extensionConstHom K d HH).codRestrict (thetaPointCoordSubfield K d HH u y)
    (fun c => F_le_Ω y (κ_mem_F y c))
  let φ : MvPolynomial (Fin (d + 1)) K →+* (thetaPointCoordSubfield K d HH u y) :=
    eval₂Hom κΩ (fun j => ⟨u y j, u_mem_Ω y j⟩)
  have hσκ : ∀ c, σ (κΩ c) = extensionConstHom K d HH c := fun c =>
    hσι (algebraMap K (MvRationalFunctionField K d) c)
  have hφ : ∀ P, (thetaPointCoordSubfield K d HH u y).subtype (φ P) = eval₂ (extensionConstHom K d HH) (u y) P := by
    intro P
    have e : (thetaPointCoordSubfield K d HH u y).subtype.comp φ = eval₂Hom (extensionConstHom K d HH) (u y) :=
      MvPolynomial.ringHom_ext (fun c => by simp [φ, κΩ]) (fun j => by simp [φ])
    exact congrArg (fun f => f P) e
  have hσφ : ∀ P, σ (φ P) = eval₂ (extensionConstHom K d HH) (u y') P := by
    intro P
    have e : σ.comp φ = eval₂Hom (extensionConstHom K d HH) (u y') :=
      MvPolynomial.ringHom_ext (fun c => by simp [φ, hσκ]) (fun j => by simp [φ]; exact hσu j)
    exact congrArg (fun f => f P) e
  have hG' : eval₂ (extensionConstHom K d HH) (u y') G ≠ 0 := fun e => hG ((hs G).mpr e)
  let dΩ : (thetaPointCoordSubfield K d HH u y) := ⟨D' 0 (u y k), D'_mem hK h y 0 _ (u_mem_Ω y k)⟩
  have hprod : φ H / φ G * dΩ = ⟨M y, weight_mem_varPointField hK h y⟩ := by
    apply Subtype.ext
    have e1 := hφ H
    have e2 := hφ G
    simp only [Subfield.coe_subtype] at e1 e2
    simp only [Subfield.coe_mul, Subfield.coe_div, e1, e2, dΩ]
    rw [← hHG]
    field_simp
  have hσd : σ dΩ = D' 0 (u y' k) := by
    have e := emb_D' hK h y y' σ hσι hσu 0 ⟨u y k, u_mem_Ω y k⟩
    rw [hσu] at e
    exact e
  have hMy' : M y' = eval₂ (extensionConstHom K d HH) (u y') H / eval₂ (extensionConstHom K d HH) (u y') G *
      D' 0 (u y' k) := by
    rw [← conj_multiplier_eq hK h y y' σ hσι hσu, ← hprod, map_mul, map_div₀, hσφ, hσφ, hσd]
  refine ⟨hG', by simp, fun i => ?_⟩
  have hd : D' i (u y' k) = D' 0 (u y' k) * u y' i := by
    have e := h.2.2.2.2.2.2.2.1 y' i k 0
    rwa [h.2.2.1 y', mul_one] at e
  simp only [eval₂_X, eval₂_one, div_one]
  rw [hMy', hd]
  ring

end
