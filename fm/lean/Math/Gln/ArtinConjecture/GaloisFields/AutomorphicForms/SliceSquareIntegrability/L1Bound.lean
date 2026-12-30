import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.ShellMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem isClosed_shell (hr : 1 ≤ r) (R : ℕ) (T : ℝ) : IsClosed (ShS (k := k) (r := r) R T) := by
  have hb : ∀ w : InfinitePlace k, Continuous fun y : RamanujanSelberg.G k r => bs w y := fun w =>
    (continuous_mnorm.comp (continuous_complexComponent_apply w)).add (continuous_mnorm.comp (continuous_complexComponent_inv w))
  have : ShS (k := k) (r := r) R T = SliceBoundedDenominatorSet R ∩ ⋂ w : InfinitePlace k, {y | bs w y ≤ T} := by
    ext y; simp [ShS]
  rw [this]
  exact (isClosed_sliceBoundedDenominatorSet R).inter (isClosed_iInter fun w => isClosed_le (hb w) continuous_const)

theorem pt_le (hr : 1 ≤ r) (K : ℝ) (hK : 0 ≤ K) (R : ℕ) (y : RamanujanSelberg.G k r) :
    ENNReal.ofReal (SliceArchWeight K y * (if y ∈ SliceBoundedDenominatorSet R then 1 else 0)) ≤
      ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * K))) * (ShS (k := k) (r := r) R (2 ^ (j + 1))).indicator 1 y := by
  have := term_le hr K hK R y 1
  simp only [OneMemClass.coe_one, one_mul] at this
  refine this.trans (le_of_eq (tsum_congr fun j => ?_))
  congr 1
  simp only [Set.indicator_apply, Pi.one_apply]
  have hiff : InDyadicShell R y j 1 ↔ y ∈ ShS (k := k) (r := r) R (2 ^ (j + 1)) := by
    simp only [InDyadicShell, ShS, OneMemClass.coe_one, one_mul, Set.mem_ofPred_eq]
  by_cases h : y ∈ ShS (k := k) (r := r) R (2 ^ (j + 1))
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

theorem card_T0_le (R : ℕ) [NeZero (R ^ 4)] (T : ℝ) (hT : 1 ≤ T) :
    ((((Finset.univ : Finset (Fin r → Fin r → Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ZMod (R ^ 4))) ×ˢ
      (Fintype.piFinset fun _ : InfinitePlace k => Fintype.piFinset fun _ : Fin r => Fintype.piFinset fun _ : Fin r =>
        Finset.Icc (-(⌈T * (2 * r * r * T)⌉ + 1)) (⌈T * (2 * r * r * T)⌉ + 1) ×ˢ
        Finset.Icc (-(⌈T * (2 * r * r * T)⌉ + 1)) (⌈T * (2 * r * r * T)⌉ + 1))).card : ℕ) : ℝ) ≤
      (R : ℝ) ^ (4 * (r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)))) *
        ((4 * r * r + 5) * T ^ 2) ^ (2 * (Fintype.card (InfinitePlace k) * (r * r))) := by
  set L : ℤ := ⌈T * (2 * r * r * T)⌉ + 1 with hL
  have hL0 : 0 ≤ L := by
    have : (0 : ℝ) ≤ T * (2 * r * r * T) := by positivity
    have := Int.ceil_nonneg this
    omega
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, Finset.card_product, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have hc : ((L + 1 - -L).toNat : ℝ) ≤ (4 * r * r + 5) * T ^ 2 := by
    have e : ((L + 1 - -L).toNat : ℝ) = 2 * (L : ℝ) + 1 := by
      have : ((L + 1 - -L).toNat : ℤ) = 2 * L + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
      exact_mod_cast this
    rw [e, hL]
    push_cast
    have h1 := Int.ceil_lt_add_one (T * (2 * r * r * T))
    have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
    nlinarith
  have e1 : ((((R : ℝ) ^ 4) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k))) ^ r) ^ r =
      (R : ℝ) ^ (4 * (r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)))) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
  have e2 : (((((L + 1 - -L).toNat : ℝ) * ((L + 1 - -L).toNat : ℝ)) ^ r) ^ r) ^ Fintype.card (InfinitePlace k) =
      ((L + 1 - -L).toNat : ℝ) ^ (2 * (Fintype.card (InfinitePlace k) * (r * r))) := by
    rw [← pow_two, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
  rw [e1, e2]
  gcongr

omit [NumberField k] [IsCMField k] in
theorem real_step2 (P : ℕ) (K : ℝ) (hK : 2 * (P : ℝ) + 1 ≤ K) (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    (2 : ℝ) ^ (-((j : ℝ) * K)) * (a * ((2 : ℝ) ^ (j + 1)) ^ 2) ^ P ≤ a ^ P * 4 ^ P * (1 / 2) ^ j := by
  have hc : (0 : ℝ) ≤ (2 : ℝ) ^ (-((j : ℝ) * K)) := Real.rpow_nonneg (by norm_num) _
  have hx : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * 4 ^ j := by
    rw [← pow_mul, show (4 : ℝ) ^ j = 2 ^ (2 * j) by rw [pow_mul]; norm_num]; ring
  have e0 : (a * ((2 : ℝ) ^ (j + 1)) ^ 2) ^ P = a ^ P * 4 ^ P * (4 : ℝ) ^ (j * P) := by
    rw [hx, mul_pow, mul_pow, pow_mul]; ring
  have h4 : (2 : ℝ) ^ (-((j : ℝ) * K)) * (4 : ℝ) ^ (j * P) ≤ (1 / 2) ^ j := by
    have e1 : (4 : ℝ) ^ (j * P) = (2 : ℝ) ^ ((2 * j * P : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    have e2 : ((1 : ℝ) / 2) ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [e1, e2, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  rw [e0]
  calc (2 : ℝ) ^ (-((j : ℝ) * K)) * (a ^ P * 4 ^ P * (4 : ℝ) ^ (j * P))
      = a ^ P * 4 ^ P * ((2 : ℝ) ^ (-((j : ℝ) * K)) * (4 : ℝ) ^ (j * P)) := by ring
    _ ≤ a ^ P * 4 ^ P * (1 / 2) ^ j := by gcongr

theorem l1_bound (hr : 1 ≤ r) (Z : Fix k r) : ∃ K₀ O : ℝ, ∀ K ≥ K₀, ∃ C : ℝ, ∀ R : ℕ, 0 < R →
    ∫⁻ y, ENNReal.ofReal (SliceArchWeight K y * (if y ∈ SliceBoundedDenominatorSet R then 1 else 0)) ∂Z.μ ≤ ENNReal.ofReal (C * (R : ℝ) ^ O) := by
  haveI := opens_meas (k := k) (r := r)
  haveI : IsFiniteMeasureOnCompacts Z.μ := Z.h.toIsFiniteMeasureOnCompacts
  set f := r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) with hf
  set P := 2 * (Fintype.card (InfinitePlace k) * (r * r)) with hP
  have hKK : Z.μ (CompactEntrySet k r 2) ≠ ⊤ := (isCompact_compactEntrySet k r 2).measure_lt_top.ne
  set m0 := (Z.μ (CompactEntrySet k r 2)).toReal with hm0
  have hm0' : Z.μ (CompactEntrySet k r 2) = ENNReal.ofReal m0 := (ENNReal.ofReal_toReal hKK).symm
  have hm0n : 0 ≤ m0 := ENNReal.toReal_nonneg
  refine ⟨2 * P + 1, ((4 * f : ℕ) : ℝ), fun K hK => ⟨m0 * ((4 * r * r + 5) ^ P * 4 ^ P) * 2, fun R hR => ?_⟩⟩
  haveI : NeZero (R ^ 4) := ⟨pow_ne_zero _ (by omega)⟩
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hmeas : ∀ j : ℕ, MeasurableSet (ShS (k := k) (r := r) R (2 ^ (j + 1))) := fun j =>
    (isClosed_shell hr R _).measurableSet
  have hQ : (0 : ℝ) ≤ m0 * ((4 * r * r + 5) ^ P * 4 ^ P) * (R : ℝ) ^ (4 * f) := by positivity
  calc ∫⁻ y, ENNReal.ofReal (SliceArchWeight K y * (if y ∈ SliceBoundedDenominatorSet R then 1 else 0)) ∂Z.μ
      ≤ ∫⁻ y, ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * K))) *
          (ShS (k := k) (r := r) R (2 ^ (j + 1))).indicator 1 y ∂Z.μ :=
        lintegral_mono fun y => pt_le hr K hK0 R y
    _ = ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * K))) * Z.μ (ShS (k := k) (r := r) R (2 ^ (j + 1))) := by
        refine (lintegral_tsum fun j => (measurable_const.mul (measurable_one.indicator (hmeas j))).aemeasurable).trans
          (tsum_congr fun j => ?_)
        simp only [Pi.mul_apply]
        rw [lintegral_const_mul _ (measurable_one.indicator (hmeas j)), lintegral_indicator_one (hmeas j)]
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (m0 * ((4 * r * r + 5) ^ P * 4 ^ P) * (R : ℝ) ^ (4 * f)) *
          ENNReal.ofReal (1 / 2) ^ j := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        have hT : (0 : ℝ) < 2 ^ (j + 1) := by positivity
        have hT1 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (measure_shell hr Z R hR _ hT) zero_le).trans ?_
        have hcard := card_T0_le (k := k) (r := r) R (2 ^ (j + 1)) hT1
        rw [hm0', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul hQ]
        refine ENNReal.ofReal_le_ofReal ?_
        have hs := real_step2 P K (by exact_mod_cast hK) (4 * r * r + 5) (by positivity) j
        have hb : ((R : ℝ) ^ (4 * f) * ((4 * r * r + 5) * ((2 : ℝ) ^ (j + 1)) ^ 2) ^ P) ≥ 0 := by positivity
        calc (2 : ℝ) ^ (-((j : ℝ) * K)) * (_ * m0)
            ≤ (2 : ℝ) ^ (-((j : ℝ) * K)) * (((R : ℝ) ^ (4 * f) * ((4 * r * r + 5) * ((2 : ℝ) ^ (j + 1)) ^ 2) ^ P) * m0) := by
              gcongr
          _ = m0 * (R : ℝ) ^ (4 * f) * ((2 : ℝ) ^ (-((j : ℝ) * K)) * ((4 * r * r + 5) * ((2 : ℝ) ^ (j + 1)) ^ 2) ^ P) := by
              ring
          _ ≤ m0 * (R : ℝ) ^ (4 * f) * ((4 * r * r + 5) ^ P * 4 ^ P * (1 / 2) ^ j) := by gcongr
          _ = m0 * ((4 * r * r + 5) ^ P * 4 ^ P) * (R : ℝ) ^ (4 * f) * (1 / 2) ^ j := by ring
    _ = ENNReal.ofReal (m0 * ((4 * r * r + 5) ^ P * 4 ^ P) * (R : ℝ) ^ (4 * f)) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.one_sub_inv_two, inv_inv]
    _ = ENNReal.ofReal (m0 * ((4 * r * r + 5) ^ P * 4 ^ P) * 2 * (R : ℝ) ^ ((4 * f : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hQ]
        congr 1; ring
end ArtinGaloisProofs.SliceL2Bound
