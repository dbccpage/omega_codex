import Gln.ForMathlib.NumberField.Place.Average

open Module Function Real IsDedekindDomain IntermediateField Height

@[fun_prop]
theorem Function.HasFiniteSupport.indicator {α M : Type*} [Zero M] {f : α → M}
    (hf : HasFiniteSupport f) (s : Set α) : HasFiniteSupport (s.indicator f) :=
  hf.subset (by simp)

theorem Real.le_exp_posLog (t : ℝ) : t ≤ exp (log⁺ t) :=
  (le_exp_log t).trans (exp_le_exp.mpr (le_max_right _ _))

theorem AbsoluteValue.log_iSup_mul {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    {c : K} (hc : c ≠ 0)
    {x : ι → K} (hx : x ≠ 0) : log (⨆ i, w (c * x i)) = log (w c) + log (⨆ i, w (x i)) := by
  obtain ⟨i, hi⟩ := ne_iff.1 hx
  have pos : 0 < ⨆ i, w (x i) := (w.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
  simp only [map_mul, ← Real.mul_iSup_of_nonneg (w.nonneg c), log_mul (w.ne_zero hc) pos.ne']

namespace NumberField

@[irreducible] noncomputable def absLogHeight {K ι : Type*} [Field K] [CharZero K]
    (x : ι → K) : ℝ :=
  letI F := adjoin ℚ {x i / x j | (i) (j)}
  ⨆ (_ : NumberField F) (j),
  logHeight (fun i ↦ (⟨x i / x j, subset_adjoin ℚ _ ⟨i, j, rfl⟩⟩ : F)) / finrank ℚ F

noncomputable def affineLogHeight {K ι : Type*} [Field K] [CharZero K] (x : ι → K) : ℝ :=
  absLogHeight fun o : Option ι ↦ o.elim 1 x

variable {ι κ : Type*} [Finite ι] [Finite κ]

section Relative

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

theorem logHeight_div_finrank_eq_placeAverage (x : ι → K) :
    logHeight x / finrank ℚ K = placeAverage fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  rw [div_eq_iff_mul_eq (mod_cast finrank_pos.ne'), mul_comm, eq_comm]
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨i, hi⟩ := ne_iff.1 ne
  have pos (v : AbsoluteValue K ℝ) : 0 < ⨆ i, v (x i) :=
    (v.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
  have infinite (v : InfinitePlace K) : (⨆ i, v (x i)) ^ v.mult ≠ 0 := (pow_pos (pos v.1) _).ne'
  have finite (v : FinitePlace K) : 0 < ⨆ i, v (x i) := pos v.1
  have := Nonempty.intro i
  choose j largest using fun w : Place K ↦ exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  have at_infinity (v : InfinitePlace K) : v (x (j (.infinite v))) = ⨆ i, v (x i) :=
    largest (.infinite v)
  have at_primes (v : FinitePlace K) : v (x (j (.finite v.maximalIdeal))) = ⨆ i, v (x i) := by
    simp only [v.apply_eq_abs_pow, largest, Real.iSup_pow fun _ ↦ apply_nonneg _ _]
  calc logHeight x = ∑ v : InfinitePlace K, log ((⨆ i, v (x i)) ^ v.mult) +
        ∑ᶠ v : FinitePlace K, log (⨆ i, v (x i)) := by
        rw [logHeight_eq_log_mulHeight, mulHeight_eq ne, ← log_finprod finite,
          ← log_prod fun v _ ↦ infinite v, log_mul (Finset.prod_ne_zero_iff.2 fun v _ ↦ infinite v)
            (finprod_ne_zero fun v ↦ (finite v).ne')]
    _ = finrank ℚ K * placeAverage fun w : Place K ↦ log (w.abs (x (j w))) := by
        rw [FinitePlace.finrank_mul_placeAverage_log_abs (by simp only [largest]; fun_prop)]
        simp only [log_pow, at_infinity, at_primes]
    _ = _ := by simp only [largest]

theorem logHeight_map_div_finrank (φ : K →+* L) (x : ι → K) :
    logHeight (fun i ↦ φ (x i)) / finrank ℚ L = logHeight x / finrank ℚ K := by
  let := φ.toAlgebra
  rw [logHeight_div_finrank_eq_placeAverage, logHeight_div_finrank_eq_placeAverage,
    ← placeAverage_under (K := K) L]
  simp only [← Place.abs_algebraMap, φ.algebraMap_toAlgebra]

theorem absLogHeight_mul_map_eq_div {Ω : Type*} [Field Ω] [CharZero Ω] (φ : K →+* Ω) (x : ι → K)
    {c : Ω} (hc : c ≠ 0) : absLogHeight (fun i ↦ c * φ (x i)) = logHeight x / finrank ℚ K := by
  let F := adjoin ℚ {c * φ (x i) / (c * φ (x j)) | (i) (j)}
  let y (j i) : F := ⟨c * φ (x i) / (c * φ (x j)), subset_adjoin ℚ _ ⟨i, j, rfl⟩⟩
  have y_eq (j i) : φ ((x j)⁻¹ * x i) = y j i := by simp [y, mul_div_mul_left, hc, inv_mul_eq_div]
  obtain ⟨ψ, image⟩ : ∃ ψ : F →ₐ[ℚ] K, ∀ j, (fun i ↦ ψ (y j i)) = (x j)⁻¹ • x := by
    have le : F ≤ φ.toRatAlgHom.fieldRange :=
      adjoin_le_iff.2 fun _ ⟨i, j, eq⟩ ↦ ⟨_, (y_eq j i).trans eq⟩
    let e : K ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
    refine ⟨e.symm.toAlgHom.comp (inclusion le), fun j ↦ funext fun i ↦ ?_⟩
    exact e.symm_apply_eq.2 (Subtype.ext (y_eq j i).symm)
  have numberField : NumberField F :=
    { to_finiteDimensional := .of_injective ψ.toLinearMap ψ.injective }
  have term (j) : logHeight (y j) / finrank ℚ F = logHeight ((x j)⁻¹ • x) / finrank ℚ K :=
    image j ▸ (logHeight_map_div_finrank ψ.toRingHom (y j)).symm
  rw [absLogHeight, ciSup_pos numberField]
  change ⨆ j, logHeight (y j) / finrank ℚ F = _
  obtain rfl | ne := eq_or_ne x 0
  · simp [term]
  obtain ⟨j, hj : x j ≠ 0⟩ := ne_iff.1 ne
  refine le_antisymm (Real.iSup_le (fun l ↦ ?_) (by positivity)) (Finite.le_ciSup_of_le j ?_)
  · rw [term]
    gcongr
    by_cases zero : x l = 0 <;> simp [zero, logHeight_smul_eq_logHeight, logHeight_nonneg]
  · rw [term, logHeight_smul_eq_logHeight _ (inv_ne_zero hj)]

theorem absLogHeight_eq_logHeight_div_finrank (x : ι → K) :
    absLogHeight x = logHeight x / finrank ℚ K := by
  simpa using absLogHeight_mul_map_eq_div (.id K) x one_ne_zero

theorem absLogHeight_eq_placeAverage (x : ι → K) :
    absLogHeight x = placeAverage fun w : Place K ↦ log (⨆ i, w.abs (x i)) :=
  (absLogHeight_eq_logHeight_div_finrank x).trans (logHeight_div_finrank_eq_placeAverage x)

end Relative

section CharZero

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

theorem absLogHeight_nonneg (x : ι → K) : 0 ≤ absLogHeight x := by
  unfold absLogHeight
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ by positivity

omit [Finite ι] in
theorem absLogHeight_of_not_isIntegral {x : ι → K} (i j : ι) (hx : ¬IsIntegral ℚ (x i / x j)) :
    absLogHeight x = 0 := by
  let F := adjoin ℚ {x i / x j | (i) (j)}
  have infinite (_ : NumberField F) : False :=
    hx ((IsIntegral.of_finite ℚ ⟨_, subset_adjoin ℚ _ ⟨i, j, rfl⟩⟩).map F.val)
  rw [absLogHeight, ciSup_neg infinite, Real.sSup_empty]

theorem exists_numberField_map_eq_of_isIntegral {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (y : ι → F), x = fun i ↦ (y i : K) :=
  have := finiteDimensional_adjoin (Set.forall_mem_range.mpr hx)
  ⟨adjoin ℚ (Set.range x), {}, fun i ↦ ⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩

theorem exists_numberField_algebraMap_eq {x : K} (hx : IsIntegral ℚ x) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (y : F), algebraMap F K y = x :=
  have := adjoin.finiteDimensional hx
  ⟨ℚ⟮x⟯, {}, AdjoinSimple.gen ℚ x, rfl⟩

omit [Finite ι] in
theorem _root_.IntermediateField.exists_eq_mul_coe_of_div_mem (F : IntermediateField ℚ K)
    {x : ι → K} (h : ∀ i j, x i / x j ∈ F) : ∃ c ≠ (0 : K), ∃ y : ι → F, x = fun i ↦ c * y i := by
  by_cases! zero : ∀ i, x i = 0
  · exact ⟨1, one_ne_zero, 0, by simp [funext_iff, zero]⟩
  · obtain ⟨i, hi⟩ := zero
    exact ⟨x i, hi, fun j ↦ ⟨x j / x i, h j i⟩, funext fun j ↦ (mul_div_cancel₀ _ hi).symm⟩

theorem exists_numberField_eq_mul_coe {x : ι → K} (hx : ∀ i j, IsIntegral ℚ (x i / x j)) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F), ∃ c ≠ (0 : K), ∃ y : ι → F,
      x = fun i ↦ c * y i := by
  obtain ⟨F, _, r, eq⟩ := exists_numberField_map_eq_of_isIntegral fun p : ι × ι ↦ hx p.1 p.2
  exact ⟨F, ‹_›, F.exists_eq_mul_coe_of_div_mem fun i j ↦ (congrFun eq (i, j)).symm ▸ (r (i, j)).2⟩

theorem absLogHeight_mul_map_comp (φ : K →+* L) {f : κ → ι} (hf : Surjective f) (x : ι → K) {c : L}
    (hc : c ≠ 0) : absLogHeight (fun j ↦ c * φ (x (f j))) = absLogHeight x := by
  obtain ⟨g, section_eq⟩ := hf.hasRightInverse
  by_cases! hx : ∀ i j, IsIntegral ℚ (x i / x j)
  ·
    obtain ⟨F, _, a, ha, x, rfl⟩ := exists_numberField_eq_mul_coe hx
    have same : logHeight (x ∘ f) = logHeight x := le_antisymm (logHeight_comp_le f x) <| by
      simpa [comp_assoc, section_eq.comp_eq_id] using logHeight_comp_le g (x ∘ f)
    simp only [map_mul, ← mul_assoc]
    calc _ = logHeight (x ∘ f) / finrank ℚ F :=
          absLogHeight_mul_map_eq_div (φ.comp (algebraMap F K)) (x ∘ f) (by simp [hc, ha])
      _ = logHeight x / finrank ℚ F := by rw [same]
      _ = _ := (absLogHeight_mul_map_eq_div (algebraMap F K) x ha).symm
  ·
    obtain ⟨i, j, hij⟩ := hx
    rw [absLogHeight_of_not_isIntegral i j hij, absLogHeight_of_not_isIntegral (g i) (g j)]
    simpa [mul_div_mul_left, hc, section_eq _] using
      mt (isIntegral_algHom_iff φ.toRatAlgHom φ.injective).1 hij

@[simp] theorem absLogHeight_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : ι → K) : absLogHeight (fun i ↦ φ (x i)) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp (φ : K →+* L) surjective_id x one_ne_zero

theorem absLogHeight_comp_equiv (e : κ ≃ ι) (x : ι → K) :
    absLogHeight (fun j ↦ x (e j)) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp (.id K) e.surjective x one_ne_zero

theorem absLogHeight_smul_comp (φ : K →+* L) (x : ι → K) {c : L} (hc : c ≠ 0) :
    absLogHeight (c • (φ ∘ x)) = absLogHeight x :=
  absLogHeight_mul_map_comp φ surjective_id x hc

theorem absLogHeight_const_mul (x : ι → K) {c : K} (hc : c ≠ 0) :
    absLogHeight (fun i ↦ c * x i) = absLogHeight x :=
  absLogHeight_smul_comp (.id K) x hc

theorem absLogHeight_eq_affineLogHeight_div {x : ι → K} {j : ι} (hj : x j ≠ 0) :
    absLogHeight x = affineLogHeight fun i ↦ x i / x j := by
  have onto : Surjective fun o : Option ι ↦ o.getD j := fun i ↦ ⟨some i, rfl⟩
  rw [← absLogHeight_mul_map_comp (.id K) onto x (inv_ne_zero hj), affineLogHeight]
  congr with (_ | i) <;> simp [hj, div_eq_inv_mul]

theorem absLogHeight₁_eq_absLogHeight (x : K) : absLogHeight₁ x = absLogHeight ![x, 1] := by
  by_cases hx : IsIntegral ℚ x
  · have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := adjoin.finiteDimensional hx }
    have eq : ![x, 1] = fun i ↦ algebraMap ℚ⟮x⟯ K (![AdjoinSimple.gen ℚ x, 1] i) := by
      ext i
      fin_cases i <;> rfl
    rw [eq, absLogHeight_map, absLogHeight_eq_logHeight_div_finrank, ← logHeight₁_eq_logHeight,
      logHeight₁_eq_log_mulHeight₁, absLogHeight₁, absMulHeight₁, dif_pos hx,
      log_rpow (mulHeight₁_pos _), inv_mul_eq_div]
  · rw [absLogHeight_of_not_isIntegral 0 1 (by simpa)]
    simp [absLogHeight₁, absMulHeight₁, hx]

theorem absLogHeight₁_eq_affineLogHeight (x : K) :
    absLogHeight₁ x = affineLogHeight fun _ : Fin 1 ↦ x := by
  rw [absLogHeight₁_eq_absLogHeight, affineLogHeight, ← absLogHeight_comp_equiv finSuccEquivLast]
  congr with i
  fin_cases i <;> rfl

@[simp] theorem affineLogHeight_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : ι → K) : affineLogHeight (fun i ↦ φ (x i)) = affineLogHeight x := by
  rw [affineLogHeight, affineLogHeight, ← absLogHeight_map φ]
  congr 1
  ext (_ | i) <;> simp

@[simp] theorem absLogHeight₁_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : K) : absLogHeight₁ (φ x) = absLogHeight₁ x := by
  simp only [absLogHeight₁_eq_affineLogHeight, affineLogHeight_map φ fun _ ↦ x]

section Coe

variable {E Ω : Type*} [Field E] [Field Ω] [CharZero Ω] [Algebra E Ω] (F : IntermediateField E Ω)

@[simp] theorem absLogHeight_coe (x : ι → F) : absLogHeight (fun i ↦ (x i : Ω)) = absLogHeight x :=
  absLogHeight_map F.val x

@[simp] theorem affineLogHeight_coe (x : ι → F) :
    affineLogHeight (fun i ↦ (x i : Ω)) = affineLogHeight x :=
  affineLogHeight_map F.val x

@[simp] theorem absLogHeight₁_coe (x : F) : absLogHeight₁ (x : Ω) = absLogHeight₁ x :=
  absLogHeight₁_map F.val x

end Coe

theorem affineLogHeight_nonneg (x : ι → K) : 0 ≤ affineLogHeight x := absLogHeight_nonneg _

theorem absLogHeight₁_nonneg (x : K) : 0 ≤ absLogHeight₁ x :=
  (absLogHeight_nonneg _).trans_eq (absLogHeight₁_eq_absLogHeight x).symm

theorem sum_absLogHeight₁_nonneg {ι : Type*} [Fintype ι] (x : ι → K) :
    0 ≤ ∑ i, absLogHeight₁ (x i) :=
  Finset.sum_nonneg fun _ _ ↦ absLogHeight₁_nonneg _

theorem absLogHeight₁_eq_logHeight₁_div_finrank {F : Type*} [Field F] [NumberField F] (x : F) :
    absLogHeight₁ x = logHeight₁ x / finrank ℚ F := by
  rw [absLogHeight₁_eq_absLogHeight, absLogHeight_eq_logHeight_div_finrank, logHeight₁_eq_logHeight]

theorem affineLogHeight_eq_absLogHeight_cons {n : ℕ} (x : Fin n → K) :
    affineLogHeight x = absLogHeight (Fin.cons 1 x : Fin (n + 1) → K) := by
  rw [affineLogHeight, ← absLogHeight_comp_equiv (finSuccEquiv n)]
  congr with i
  cases i using Fin.cases <;> simp

@[simp] theorem absLogHeight_zero : absLogHeight (0 : ι → K) = 0 := by
  simpa [absLogHeight_eq_logHeight_div_finrank,
    ← Pi.zero_def] using absLogHeight_map (algebraMap ℚ K) (0 : ι → ℚ)

@[simp] theorem absLogHeight_one : absLogHeight (fun _ : ι ↦ (1 : K)) = 0 := by
  simpa [absLogHeight_eq_logHeight_div_finrank] using absLogHeight_map (algebraMap ℚ K) (1 : ι → ℚ)

theorem absLogHeight_pow (x : ι → K) (n : ℕ) :
    absLogHeight (fun i ↦ x i ^ n) = n * absLogHeight x := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  by_cases! hx : ∀ i j, IsIntegral ℚ (x i / x j)
  · obtain ⟨F, _, c, hc, x, rfl⟩ := exists_numberField_eq_mul_coe hx
    simp only [mul_pow, absLogHeight_const_mul _ hc, absLogHeight_const_mul _ (pow_ne_zero n hc),
      ← IntermediateField.coe_pow, absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank]
    rw [← Pi.pow_def, logHeight_pow, mul_div_assoc]
  · obtain ⟨i, j, hij⟩ := hx
    rw [absLogHeight_of_not_isIntegral i j hij, mul_zero]
    exact absLogHeight_of_not_isIntegral i j (by rwa [← div_pow, IsIntegral.pow_iff hn])

theorem absLogHeight_mul_of_pow_eq_one (x : ι → K) {ζ : ι → K} {n : ℕ} (hn : n ≠ 0)
    (hζ : ∀ i, ζ i ^ n = 1) : absLogHeight (fun i ↦ ζ i * x i) = absLogHeight x := by
  refine mul_left_cancel₀ (a := (n : ℝ)) (mod_cast hn) ?_
  simp only [← absLogHeight_pow, mul_pow, hζ, one_mul]

@[simp] theorem absLogHeight₁_pow (x : K) (n : ℕ) :
    absLogHeight₁ (x ^ n) = n * absLogHeight₁ x := by
  simp only [absLogHeight₁_eq_absLogHeight, ← absLogHeight_pow]
  congr with i
  fin_cases i <;> simp

@[simp] theorem absLogHeight₁_neg (x : K) : absLogHeight₁ (-x) = absLogHeight₁ x := by
  simpa only [absLogHeight₁_pow, mul_right_inj' (by simp : ((2 : ℕ) : ℝ) ≠ 0)] using
    congrArg absLogHeight₁ (neg_sq x)

@[simp] theorem absLogHeight₁_inv (x : K) : absLogHeight₁ x⁻¹ = absLogHeight₁ x := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [inv_zero]
  simp only [absLogHeight₁_eq_absLogHeight]
  rw [← absLogHeight_mul_map_comp (.id K) (Equiv.swap 0 1).surjective ![x⁻¹, 1] hx]
  congr with i
  fin_cases i <;> simp [hx]

@[simp] theorem absLogHeight₁_zpow (x : K) (n : ℤ) :
    absLogHeight₁ (x ^ n) = |(n : ℝ)| * absLogHeight₁ x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

theorem absLogHeight₁_ratCast (q : ℚ) : absLogHeight₁ (q : K) = log (max q.num.natAbs q.den) := by
  rw [← eq_ratCast (algebraMap ℚ K), absLogHeight₁_map, absLogHeight₁_eq_logHeight₁_div_finrank,
    Rat.logHeight₁_eq_log_max]
  simp

@[simp] theorem absLogHeight₁_natCast (n : ℕ) : absLogHeight₁ (n : K) = log n := by
  rw [← Rat.cast_natCast, absLogHeight₁_ratCast, ← log_of_nat_eq_posLog,
    posLog_eq_log_max_one n.cast_nonneg]
  simp [max_comm]

@[simp] theorem absLogHeight₁_zero : absLogHeight₁ (0 : K) = 0 := by
  simpa using absLogHeight₁_natCast (K := K) 0

@[simp] theorem absLogHeight₁_one : absLogHeight₁ (1 : K) = 0 := by
  simpa using absLogHeight₁_natCast (K := K) 1

@[simp] theorem absLogHeight₁_ofNat (n : ℕ) [n.AtLeastTwo] :
    absLogHeight₁ (ofNat(n) : K) = log ofNat(n) :=
  absLogHeight₁_natCast n

@[simp] theorem absLogHeight₁_intCast (n : ℤ) : absLogHeight₁ (n : K) = log n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

end CharZero

section NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem finrank_mul_absLogHeight (x : ι → K) : finrank ℚ K * absLogHeight x = logHeight x := by
  rw [absLogHeight_eq_logHeight_div_finrank, mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]

theorem finrank_mul_absLogHeight₁ (x : K) : finrank ℚ K * absLogHeight₁ x = logHeight₁ x := by
  rw [absLogHeight₁_eq_logHeight₁_div_finrank, mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]

theorem Place.log_iSup_abs_elim_one (w : Place K) (x : ι → K) :
    log (⨆ o : Option ι, w.abs (o.elim 1 x)) = log⁺ (⨆ i, w.abs (x i)) := by
  have iSup_eq : ⨆ o : Option ι, w.abs (o.elim 1 x) = max 1 (⨆ i, w.abs (x i)) := by
    refine le_antisymm (ciSup_le ?_) (max_le ?_ ?_)
    · rintro (_ | i)
      · simp
      · exact le_max_of_le_right (Finite.le_ciSup_of_le i le_rfl)
    · exact Finite.le_ciSup_of_le none (by simp)
    · exact Real.iSup_le (fun i ↦ Finite.le_ciSup_of_le (some i) le_rfl)
        (Real.iSup_nonneg fun _ ↦ w.abs.nonneg _)
  rw [iSup_eq, posLog_eq_log_max_one (Real.iSup_nonneg fun _ ↦ w.abs.nonneg _)]

theorem affineLogHeight_eq_placeAverage (x : ι → K) :
    affineLogHeight x = placeAverage fun w : Place K ↦ log⁺ (⨆ i, w.abs (x i)) := by
  simp only [affineLogHeight, absLogHeight_eq_placeAverage, Place.log_iSup_abs_elim_one]

theorem absLogHeight₁_eq_placeAverage (x : K) :
    absLogHeight₁ x = placeAverage fun w : Place K ↦ log⁺ (w.abs x) := by
  simp only [absLogHeight₁_eq_affineLogHeight, affineLogHeight_eq_placeAverage, ciSup_const]

theorem absLogHeight₁_eq_embeddings_add_primeAverage (x : K) :
    absLogHeight₁ x = (∑ σ : K →+* ℂ, log⁺ ‖σ x‖) / finrank ℚ K +
      primeAverage fun v : HeightOneSpectrum (𝓞 K) ↦ ((-v.ord x)⁺ : ℤ) := by
  have hlocal (v : HeightOneSpectrum (𝓞 K)) :
      log⁺ ((Place.finite v).abs x) = ((-v.ord x)⁺ : ℤ) * (Place.finite v).valueGroupStep := by
    rw [posLog_apply, Place.log_abs_finite, posPart_def, max_comm]
    simp [max_mul_of_nonneg _ _ (Place.finite v).valueGroupStep_nonneg]
  rw [absLogHeight₁_eq_placeAverage, placeAverage_eq_embeddings_add_primeAverage hlocal]
  simp only [Place.abs_infinite, InfinitePlace.apply]

theorem Place.abs_le_exp_log_iSup (w : Place K) (x : ι → K) (i : ι) :
    w.abs (x i) ≤ exp (log (⨆ i, w.abs (x i))) :=
  (Finite.le_ciSup (fun i ↦ w.abs (x i)) i).trans (le_exp_log _)

theorem Place.abs_le_exp_posLog_iSup (w : Place K) (x : ι → K) (i : ι) :
    w.abs (x i) ≤ exp (log⁺ (⨆ i, w.abs (x i))) :=
  (Finite.le_ciSup (fun i ↦ w.abs (x i)) i).trans (le_exp_posLog _)

theorem Place.pow_arch_le_exp (w : Place K) {c t : ℝ} (hc : 0 ≤ c) (le : c ≤ exp t) :
    c ^ w.arch ≤ exp (w.arch * t) := by
  rw [exp_nat_mul]
  gcongr

theorem hasFiniteSupport_log_abs_apply (x : ι → K) (c : Place K → ι) :
    HasFiniteSupport fun w : Place K ↦ log (w.abs (x (c w))) :=
  (Set.finite_iUnion fun i ↦ Place.hasFiniteSupport_log_abs (x i)).subset fun w hw ↦
    Set.mem_iUnion.2 ⟨c w, hw⟩

theorem absLogHeight_le_placeAverage {x : ι → K} (hx : x ≠ 0) {f : Place K → ℝ}
    (hf : ∀ w i, w.abs (x i) ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    absLogHeight x ≤ placeAverage f := by
  obtain ⟨j, hj⟩ := ne_iff.mp hx
  rw [absLogHeight_eq_placeAverage]
  refine placeAverage_mono fun w ↦ ?_
  have hpos : 0 < ⨆ i, w.abs (x i) := (w.abs.pos hj).trans_le (Finite.le_ciSup_of_le j le_rfl)
  rw [log_le_iff_le_exp hpos]
  exact Real.iSup_le (hf w) (exp_nonneg _)

theorem affineLogHeight_le_placeAverage {x : ι → K} {f : Place K → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    (hf : ∀ w i, w.abs (x i) ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    affineLogHeight x ≤ placeAverage f := by
  refine absLogHeight_le_placeAverage (ne_iff.mpr ⟨none, one_ne_zero⟩) ?_
  rintro w (_ | i)
  · simpa using hf₀ w
  · exact hf w i

theorem absLogHeight₁_le_placeAverage {x : K} {f : Place K → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    (hf : ∀ w, w.abs x ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    absLogHeight₁ x ≤ placeAverage f := by
  rw [absLogHeight₁_eq_affineLogHeight]
  exact affineLogHeight_le_placeAverage hf₀ fun w _ ↦ hf w

theorem affineLogHeight_le_of_forall_place {x : ι → K} {y : κ → K} {C : ℝ} (hC : 0 ≤ C) (D : ℕ)
    (le : ∀ (w : Place K) (M : ℝ), 1 ≤ M → (∀ j, w.abs (y j) ≤ M) →
      ∀ i, w.abs (x i) ≤ C ^ w.arch * M ^ D) :
    affineLogHeight x ≤ D * affineLogHeight y + log⁺ C := by
  rw [affineLogHeight_eq_placeAverage y, ← placeAverage_const_mul,
    ← placeAverage_arch_mul (K := K) (log⁺ C), ← placeAverage_add]
  refine affineLogHeight_le_placeAverage
    (fun w ↦ by positivity [@posLog_nonneg (⨆ j, w.abs (y j)), @posLog_nonneg C]) fun w i ↦ ?_
  grw [le w _ (one_le_exp posLog_nonneg) (w.abs_le_exp_posLog_iSup y),
    w.pow_arch_le_exp hC (le_exp_posLog C), exp_add, exp_nat_mul _ D, mul_comm]

theorem abs_log_abs_le_finrank_mul_absLogHeight₁ (x : K) (w : Place K) :
    |log (w.abs x)| ≤ finrank ℚ K * absLogHeight₁ x := by
  have upper (y : K) : log (w.abs y) ≤ finrank ℚ K * absLogHeight₁ y := by
    grw [absLogHeight₁_eq_placeAverage, ← le_finrank_mul_placeAverage (fun _ ↦ posLog_nonneg) w]
    exact le_max_right _ _
  exact abs_le'.mpr ⟨upper x, by simpa using upper x⁻¹⟩

theorem abs_log_norm_le_finrank_mul_absLogHeight₁ (x : K) (σ : K →+* ℂ) :
    |log ‖σ x‖| ≤ finrank ℚ K * absLogHeight₁ x := by
  simpa using abs_log_abs_le_finrank_mul_absLogHeight₁ x (.infinite (InfinitePlace.mk σ))

theorem placeAverage_abs_log_abs (x : K) :
    placeAverage (fun w : Place K ↦ |log (w.abs x)|) = 2 * absLogHeight₁ x := by
  have abs_log (t : ℝ) : |log t| = 2 * log⁺ t - log t := by
    linarith [half_mul_log_add_log_abs (x := t)]
  simp only [abs_log]
  rw [placeAverage_sub, placeAverage_const_mul, ← absLogHeight₁_eq_placeAverage,
    placeAverage_log_abs, sub_zero]

theorem primeAverage_posPart_ord_le_absLogHeight₁ (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.ord x)⁺ : ℤ)) ≤ absLogHeight₁ x := by
  rw [← absLogHeight₁_inv, absLogHeight₁_eq_embeddings_add_primeAverage]
  simp only [HeightOneSpectrum.ord_inv, neg_neg, le_add_iff_nonneg_left]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ posLog_nonneg) (Nat.cast_nonneg _)

theorem primeAverage_le_absLogHeight₁ {L : Type*} [Field L] [NumberField L] [Algebra K L] {x : L}
    {b : HeightOneSpectrum (𝓞 K) → ℝ} (finite : b.HasFiniteSupport)
    (le : ∀ Q : HeightOneSpectrum (𝓞 L),
      0 < b (Q.under (𝓞 K)) → Q.asIdeal.ramificationIdx (𝓞 K) * b (Q.under (𝓞 K)) ≤ Q.ord x) :
    primeAverage b ≤ absLogHeight₁ x := by
  grw [← primeAverage_under L finite, ← primeAverage_posPart_ord_le_absLogHeight₁]
  refine primeAverage_mono (fun Q ↦ ?_) (.fun_mul_right _ (finite_preimage_under L finite))
  obtain nonpos | pos := le_or_gt (b (Q.under (𝓞 K))) 0
  · grw [nonpos, mul_zero, ← posPart_nonneg, Int.cast_zero]
  · grw [le Q pos, ← le_posPart]

end NumberField

section Algebraic

instance isAlgebraic_rat_algebraicClosure (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
  Algebra.IsAlgebraic.trans ℚ K _

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem exists_numberField_tuple_eq_coe (x : ι → K) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (y : ι → F), x = fun i ↦ (y i : K) :=
  exists_numberField_map_eq_of_isIntegral fun i ↦ Algebra.IsIntegral.isIntegral (x i)

theorem exists_numberField_map_eq₂ (x : ι → K) (y : κ → K) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (x' : ι → F) (y' : κ → F),
      (x = fun i ↦ (x' i : K)) ∧ y = fun j ↦ (y' j : K) := by
  obtain ⟨F, hF, z, hz⟩ := exists_numberField_tuple_eq_coe (Sum.elim x y)
  exact ⟨F, hF, z ∘ Sum.inl, z ∘ Sum.inr, congr($hz ∘ Sum.inl), congr($hz ∘ Sum.inr)⟩

end Algebraic

end NumberField
