module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.ExpansionTheta

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex

variable {g M : ℕ}

private def shiftIndex (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def shiftExponent (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) (p : SiegelIndex g) : ℤ :=
  shiftIndex M c n p.1.1 * shiftIndex M c n p.1.2

private def shiftPhase (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) : ℤ :=
  8 * ∑ j, shiftIndex M c n j * ((c.2 j : ℕ) : ℤ)

private def shiftWeight (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) : ℤ :=
  (s.map fun j => shiftIndex M c n j).prod

private def shiftCoeff (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) : ℂ :=
  monomialWeight s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) * levelRoot M ^ shiftPhase M c n

private theorem shiftIndex_cast (hM : 0 < M) (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    (shiftIndex M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [shiftIndex]
  push_cast
  field_simp

private theorem isAdmissibleExponent_shiftExponent (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) :
    IsAdmissibleExponent (shiftExponent M c n) := by
  intro p
  simp only [shiftExponent, diagIndex, abs_mul]
  have h := two_mul_le_add_sq |shiftIndex M c n p.1.1| |shiftIndex M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem abs_shiftIndex_le (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    |shiftIndex M c n j| ≤ exponentTrace (shiftExponent M c n) := by
  have h1 : shiftIndex M c n j * shiftIndex M c n j ≤ exponentTrace (shiftExponent M c n) := by
    unfold exponentTrace shiftExponent diagIndex
    exact Finset.single_le_sum (f := fun i => shiftIndex M c n i * shiftIndex M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 := Int.le_self_sq |shiftIndex M c n j|
  rw [sq_abs, sq] at h2
  exact h2.trans h1

private theorem finite_shiftExponent (hM : 0 < M) (c : Characteristic g M) (B : ℕ) :
    {n : Fin g → ℤ | exponentTrace (shiftExponent M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : exponentTrace (shiftExponent M c n) ≤ B := hn
  have hj : ∀ j, |shiftIndex M c n j| ≤ B := fun j => (abs_shiftIndex_le c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := abs_le.1 (hj j)
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    simp only [shiftIndex] at h
    rcases le_or_gt 0 (n j) with hn0 | hn0
    · nlinarith [mul_le_mul_of_nonneg_right hM1 hn0]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 hn0.le]

private theorem shiftCoeff_mul_seriesTerm (hM : 0 < M) (s : Multiset (Fin g)) (c : Characteristic g M)
    (n : Fin g → ℤ) (x : BaseIndex g → ℂ) :
    shiftCoeff s M c n * seriesTerm M 0 (shiftExponent M c n) x =
      monomialWeight s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        thetaTerm (baseMatrix x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := shiftIndex_cast hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (shiftExponent M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [shiftExponent, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, shiftIndex M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [shiftCoeff, shiftPhase, seriesTerm, thetaTerm, baseMatrix, dotProduct_siegelMatrix_mulVec, pow_zero, one_mul,
    Complex.exp_add, levelRoot, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem hasSum_nullMoment (hM : 0 < M) (s : Multiset (Fin g)) (c : Characteristic g M) (x : baseOpen g) :
    HasSum (fun n => shiftCoeff s M c n * seriesTerm M 0 (shiftExponent M c n) x.1) ((nullMoment s M c).1 x) ∧
      Summable fun n => ‖shiftCoeff s M c n * seriesTerm M 0 (shiftExponent M c n) x.1‖ := by
  have hs := summable_norm_thetaMoment s (τ := baseMatrix x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [shiftCoeff_mul_seriesTerm hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem seriesCoeff_nullMoment (hM : 0 < M) (s : Multiset (Fin g)) (c : Characteristic g M)
    (m : SiegelIndex g → ℤ) : ∃ S : Finset (Fin g → ℤ), (∀ n ∈ S, shiftExponent M c n = m) ∧
      seriesCoeff M 0 m (nullMoment s M c) = ∑ n ∈ S, shiftCoeff s M c n := by
  classical
  have hfin : ∀ D B : ℕ,
      {n : Fin g → ℤ | (fun _ => 0) n ≤ D ∧ exponentTrace (shiftExponent M c n) ≤ B}.Finite := fun D B => by
    simp only [zero_le, true_and]
    exact finite_shiftExponent hM c B
  rw [seriesCoeff_eq_tsum hM (d := fun _ => 0) (isAdmissibleExponent_shiftExponent M c) hfin
    (hasSum_nullMoment hM s c) 0 m]
  refine ⟨(finite_shiftExponent hM c (exponentTrace m).toNat).toFinset.filter fun n => shiftExponent M c n = m,
    fun n hn => (Finset.mem_filter.1 hn).2, ?_⟩
  rw [tsum_eq_sum (s := (finite_shiftExponent hM c (exponentTrace m).toNat).toFinset) fun n hn => ?_,
    Finset.sum_filter]
  · simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    split_ifs with h
    · rw [h.2] at hn
      exact absurd (Int.self_le_toNat _) hn
    · rfl

private theorem shiftWeight_cons (j : Fin g) (s : Multiset (Fin g)) (c : Characteristic g M) (n : Fin g → ℤ) :
    shiftWeight (j ::ₘ s) M c n = shiftIndex M c n j * shiftWeight s M c n := by
  simp [shiftWeight]

private theorem pow_mul_monomialWeight (hM : 0 < M) (s : Multiset (Fin g)) (c : Characteristic g M)
    (n : Fin g → ℤ) :
    (M : ℂ) ^ Multiset.card s * monomialWeight s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) = shiftWeight s M c n := by
  induction s using Multiset.induction_on with
  | empty => simp [monomialWeight, shiftWeight]
  | cons j s ih =>
    rw [monomialWeight_cons, Multiset.card_cons, pow_succ, shiftWeight_cons, Int.cast_mul, ← ih, shiftIndex_cast hM]
    ring

private theorem abs_shiftWeight_le (s : Multiset (Fin g)) (c : Characteristic g M) (n : Fin g → ℤ) {T : ℕ}
    (hT : ∀ j, |shiftIndex M c n j| ≤ T) : |shiftWeight s M c n| ≤ (T : ℤ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [shiftWeight]
  | cons j s ih =>
    rw [shiftWeight_cons, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hT j) ih (abs_nonneg _) (Int.natCast_nonneg T)

private theorem card_le_of_shiftExponent_eq (hM : 0 < M) (c : Characteristic g M) (m : SiegelIndex g → ℤ)
    (S : Finset (Fin g → ℤ)) (hS : ∀ n ∈ S, shiftExponent M c n = m) : S.card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ shiftIndex M c n j))
    (s := S) (t := (Finset.univ : Finset (Fin g → Bool))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro n hn n' hn' he
    funext j
    have h1 : shiftIndex M c n j * shiftIndex M c n j = shiftIndex M c n' j * shiftIndex M c n' j := by
      have := congrFun ((hS n hn).trans (hS n' hn').symm) (diagIndex j)
      simpa [shiftExponent, diagIndex] using this
    have h2 := congrFun he j
    simp only [decide_eq_decide] at h2
    have h3 : shiftIndex M c n j = shiftIndex M c n' j := by
      rcases mul_self_eq_mul_self_iff.1 h1 with h | h
      · exact h
      · by_cases ha : 0 ≤ shiftIndex M c n j
        · have hb := h2.1 ha
          omega
        · have hb : ¬ 0 ≤ shiftIndex M c n' j := fun hb => ha (h2.2 hb)
          omega
    simp only [shiftIndex] at h3
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem levelRoot_pow_period (hM : 0 < M) : levelRoot M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [levelRoot, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem levelRoot_zpow (hM : 0 < M) (e : ℤ) :
    levelRoot M ^ e = levelRoot M ^ (e % ((8 * M ^ 2 : ℕ) : ℤ)).toNat := by
  have h0 : levelRoot M ≠ 0 := Complex.exp_ne_zero _
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  conv_lhs => rw [← Int.emod_add_mul_ediv e ((8 * M ^ 2 : ℕ) : ℤ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, levelRoot_pow_period hM, _root_.one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')]

private theorem intSeries_nullMoment (hM : 0 < M) (s : Multiset (Fin g)) (c : Characteristic g M) :
    IntSeries M 0 (2 ^ g) (Multiset.card s) (((M : ℂ) ^ Multiset.card s) • nullMoment s M c) := by
  classical
  refine ⟨(IsThetaSeries.mono le_top (isThetaSeries_nullMoment hM s c)).smul (Subfield.mem_top _),
    ⟨fun τ => (M : ℂ) ^ Multiset.card s * levelMoment s M τ 0 c, fun x => by rw [pow_zero, one_mul]; rfl⟩,
    fun m => ?_⟩
  obtain ⟨S, hS, hcoeff⟩ := seriesCoeff_nullMoment hM s c m
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  let k : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n =>
    ⟨(shiftPhase M c n % ((8 * M ^ 2 : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (shiftPhase M c n) hK
      have h2 := Int.emod_nonneg (shiftPhase M c n) hK.ne'
      omega⟩
  refine ⟨fun j => ∑ n ∈ S, if k n = j then shiftWeight s M c n else 0, ?_, ?_⟩
  · rw [map_smul, hcoeff, smul_eq_mul, Finset.mul_sum]
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [shiftCoeff, ← mul_assoc, pow_mul_monomialWeight hM, levelRoot_zpow hM]
  · have hT : ∀ n ∈ S, |shiftWeight s M c n| ≤ (((exponentTrace m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s :=
      fun n hn => abs_shiftWeight_le s c n fun j => (abs_shiftIndex_le c n j).trans (by
        rw [hS n hn]
        push_cast
        linarith [Int.self_le_toNat (exponentTrace m)])
    have hcard := card_le_of_shiftExponent_eq hM c m S hS
    calc ∑ j, |∑ n ∈ S, if k n = j then shiftWeight s M c n else 0|
        ≤ ∑ j, ∑ n ∈ S, |if k n = j then shiftWeight s M c n else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |shiftWeight s M c n| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ n ∈ S, (((exponentTrace m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := Finset.sum_le_sum hT
      _ = (S.card : ℤ) * (((exponentTrace m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ g : ℕ) : ℤ) * (((exponentTrace m).toNat : ℤ) + 1) ^ Multiset.card s := by
          push_cast
          gcongr
          exact_mod_cast hcard

private theorem card_siegelIndex_eq (g : ℕ) : Fintype.card (SiegelIndex g) = relDim g := by
  unfold relDim
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private def columnWeight : BaseIndex g → Multiset (Fin g) := fun t => t.elim 0 fun p => p.1.1 ::ₘ p.1.2 ::ₘ 0

private def frameEntry (M : ℕ) (f : Frame g M) (s t : BaseIndex g) : BaseRing g :=
  ((M : ℂ) ^ Multiset.card (columnWeight t)) • nullMoment (columnWeight t) M (f s)

private theorem derivation_thetaNull (hM : 0 < M) (c : Characteristic g M) (t : BaseIndex g) :
    AbcNumberFields.Preliminaries₃.smoothRing.derivation (baseOpen g) (Pi.single t 1) (thetaNull M c) =
      (t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • baseScale g) *
        ((M : ℂ) ^ Multiset.card (columnWeight t)) • nullMoment (columnWeight t) M c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [thetaNull, Derivation.leibniz, derivation_baseScale]
  cases t with
  | none =>
    simp [derivation_none_nullMoment, columnWeight]
  | some p =>
    have hc : Multiset.card (p.1.1 ::ₘ p.1.2 ::ₘ (0 : Multiset (Fin g))) = 2 := by simp
    simp only [derivation_some_nullMoment, columnWeight, Option.elim_some, hc, reduceCtorEq, ↓reduceIte,
      smul_zero, add_zero]
    rw [smul_eq_mul, mul_smul_comm, smul_mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hM')]

private theorem frameForm_eq (hM : 0 < M) (f : Frame g M) :
    ((M : ℂ) ^ (2 * relDim g)) • frameForm M f = baseScale g ^ frameDeg g * (Matrix.of (frameEntry M f)).det := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hn := card_siegelIndex_eq g
  have hk : frameDeg g = relDim g + (2 * g + 3) := by
    simp only [frameDeg]
    ring
  have hA : (Matrix.of fun s t : BaseIndex g =>
      AbcNumberFields.Preliminaries₃.smoothRing.derivation (baseOpen g) (Pi.single t 1) (thetaNull M (f s))) =
      Matrix.of fun s t => (fun t : BaseIndex g => t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • baseScale g) t *
        Matrix.of (frameEntry M f) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, derivation_thetaNull hM]
    rfl
  have hJ : AbcNumberFields.Preliminaries₃.smoothRing.jacobian (fun s => thetaNull M (f s)) =
      ((2 * Real.pi * I / (M : ℂ) ^ 2) • baseScale g) ^ relDim g * (Matrix.of (frameEntry M f)).det := by
    rw [AbcNumberFields.Preliminaries₃.smoothRing.jacobian, hA, det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, hn]
  have hs : (M : ℂ) ^ (2 * relDim g) * ((2 * Real.pi * I) ^ relDim g)⁻¹ * (2 * Real.pi * I / (M : ℂ) ^ 2) ^ relDim g
      = 1 := by
    rw [div_pow, ← pow_mul]
    field_simp [Complex.two_pi_I_ne_zero]
  have key : algebraMap ℂ (BaseRing g) ((M : ℂ) ^ (2 * relDim g)) *
      algebraMap ℂ (BaseRing g) ((2 * Real.pi * I) ^ relDim g)⁻¹ *
      algebraMap ℂ (BaseRing g) (2 * Real.pi * I / (M : ℂ) ^ 2) ^ relDim g = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, hs, map_one]
  rw [frameForm, modularJacobian, hJ, hn, hk]
  simp only [Algebra.smul_def]
  linear_combination (baseScale g ^ (relDim g + (2 * g + 3)) * (Matrix.of (frameEntry M f)).det) * key

theorem intSeries_frameForm (hM : 0 < M) (f : Frame g M) :
    IntSeries M (frameDeg g) (frameH g) (frameE g) (((M : ℂ) ^ (2 * relDim g)) • frameForm M f) := by
  classical
  rw [frameForm_eq hM f]
  have hn := card_siegelIndex_eq g
  have hE : ∀ s t, IntSeries M 0 (2 ^ g) 2 (frameEntry M f s t) := fun s t =>
    (intSeries_nullMoment hM (columnWeight t) (f s)).mono le_rfl (by cases t <;> simp [columnWeight])
  have hP : ∀ σ : Equiv.Perm (BaseIndex g), IntSeries M 0 ((2 ^ relDim g * 2 ^ g) ^ (relDim g + 1))
      ((relDim g + 1) * (2 + relDim g)) (∏ i, Matrix.of (frameEntry M f) (σ i) i) := fun σ => by
    have h := intSeries_prod hM Finset.univ (fun _ => 0) (fun _ => 2 ^ g) (fun _ => 2)
      (fun i => Matrix.of (frameEntry M f) (σ i) i) fun i _ => hE _ _
    convert h using 2 <;> simp [Finset.card_univ, Fintype.card_option, hn]
  have hD : IntSeries M 0 ((relDim g + 1).factorial * (2 ^ relDim g * 2 ^ g) ^ (relDim g + 1))
      ((relDim g + 1) * (2 + relDim g)) (Matrix.of (frameEntry M f)).det := by
    rw [Matrix.det_apply]
    have h := intSeries_sum Finset.univ (fun _ => (2 ^ relDim g * 2 ^ g) ^ (relDim g + 1))
      (fun σ : Equiv.Perm (BaseIndex g) => Equiv.Perm.sign σ • ∏ i, Matrix.of (frameEntry M f) (σ i) i)
      fun σ _ => by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
        simpa [Int.units_natAbs] using (hP σ).zsmul (Equiv.Perm.sign σ : ℤ)
    convert h using 2
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_option, hn]
  have h := ((intSeries_baseScale (g := g) hM).pow hM (frameDeg g)).mul hM hD
  rw [hn, show 1 * frameDeg g + 0 = frameDeg g by ring] at h
  refine h.mono ?_ ?_
  · have h1 : 2 ^ relDim g * (2 ^ relDim g * 1) ^ frameDeg g *
        ((relDim g + 1).factorial * (2 ^ relDim g * 2 ^ g) ^ (relDim g + 1)) =
        (relDim g + 1).factorial * 2 ^ (relDim g + relDim g * frameDeg g + (relDim g + g) * (relDim g + 1)) := by
      ring
    rw [h1, frameH]
    gcongr
    nlinarith [Nat.zero_le (relDim g * frameDeg g), Nat.zero_le (g * frameDeg g), Nat.zero_le (relDim g * g),
      Nat.zero_le (relDim g * relDim g)]
  · rw [frameE]
    nlinarith [Nat.zero_le (relDim g * frameDeg g), Nat.zero_le (relDim g * relDim g)]

end AbcNumberFields.ThetaHeights.Relations
