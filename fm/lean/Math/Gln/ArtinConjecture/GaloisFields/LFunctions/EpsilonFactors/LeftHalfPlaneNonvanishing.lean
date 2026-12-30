import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.LevelSubgroup
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.TrivialRepresentationGL1
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.ResidueCardinalityPowers₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b
variable {x : LocalCorrespondence.LF}

theorem qR_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by exact_mod_cast ArtinGaloisProofs.ResidueCardinalityPowers₂.q_gt x

theorem norm_unif (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ) ^ (-1 : ℤ) := by
  rw [FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [LocalCorrespondence.LF.q]
  erw [WithZero.unzero_coe]
  simp

theorem norm_pow_unif (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 1 ≤ e) :
    0 < ‖(ϖ : x.K) ^ e‖ ∧ ‖(ϖ : x.K) ^ e‖ < 1 := by
  refine ⟨norm_pos_iff.2 (pow_ne_zero _ ϖ.ne_zero), ?_⟩
  rw [norm_pow, norm_unif ϖ h]
  refine pow_lt_one₀ (by positivity) ?_ (by omega)
  rw [_root_.zpow_neg_one]
  exact inv_lt_one_of_one_lt₀ (qR_gt x)

theorem norm_near {a : x.K} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  have h1 : ‖(1 : x.K)‖ = 1 := norm_one
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := (1 : x.K)) (by rw [h1]; exact h.ne)
  rwa [sub_add_cancel, h1, max_eq_right h.le] at this

theorem ev_val {n : ℕ} (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.ev W g.val = W g := by
  have hd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [LocalCorrespondence.ev, dif_pos hd]
  congr 1
  exact Units.ext rfl

theorem ev_ne {n : ℕ} {W : x.G n → ℂ} {M : Matrix (Fin n) (Fin n) x.K} (h : LocalCorrespondence.ev W M ≠ 0) :
    ∃ g : x.G n, g.val = M ∧ W g ≠ 0 := by
  unfold LocalCorrespondence.ev at h
  split at h
  · exact ⟨_, rfl, h⟩
  · exact absurd rfl h

theorem absDetCpow_one (a : x.G 1) (z : ℂ) (h : ‖a.val 0 0‖ = 1) : absDetCpow a z = 1 := by
  simp [absDetCpow, h]

theorem absDetCpow_ne (a : x.G 1) (z : ℂ) : absDetCpow a z ≠ 0 := by
  have hd : a.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
  rw [Matrix.det_fin_one] at hd
  simp [absDetCpow, Complex.cpow_eq_zero_iff, hd]

theorem norm_entry_eq_one_glOne_maximalCompact (k : RamanujanSelberg.KO x.v 1) : ‖k.1.val 0 0‖ = 1 := by
  have h := (mem_maximalCompact_iff_mem_integralGL.2 k.2).1.2
  rwa [Matrix.det_fin_one] at h

local instance instCompactSpaceSubtypeGeneralLinearGroupFinOfNatNatAdicCompletionRingOfIntegersFVMemSubgroupKO : CompactSpace (RamanujanSelberg.KO x.v 1) := isCompact_iff_compactSpace.1 isCompact_integralGL₄
local instance instBorelSpaceSubtypeGeneralLinearGroupFinOfNatNatAdicCompletionRingOfIntegersFVMemSubgroupKO : BorelSpace (RamanujanSelberg.KO x.v 1) := ⟨rfl⟩

def el (ϖ : x.Kˣ) (k : ℤ) (kk : RamanujanSelberg.KO x.v 1) : x.G 1 := RamanujanSelberg.blockScalarDiagonal 1 (ϖ ^ k) * kk.1

theorem shellElement_val (ϖ : x.Kˣ) (k : ℤ) (kk : RamanujanSelberg.KO x.v 1) : (el ϖ k kk).val 0 0 = ((ϖ ^ k : x.Kˣ) : x.K) * kk.1.val 0 0 := by
  simp [el, ArtinGaloisProofs.a5_e1b.scalarMatrix_val_eq_smul]

theorem norm_shellElement (ϖ : x.Kˣ) (k : ℤ) (kk : RamanujanSelberg.KO x.v 1) : ‖(el ϖ k kk).val 0 0‖ = ‖(ϖ : x.K)‖ ^ k := by
  rw [shellElement_val, norm_mul, norm_entry_eq_one_glOne_maximalCompact, mul_one, Units.val_zpow_eq_zpow_val, norm_zpow]

theorem integral_glOne_eq_tsum_shells (D : LocalCorrespondence.Ms x) (f : x.G 1 → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D f = ∑' k : ℤ, ∫ kk : RamanujanSelberg.KO x.v 1, f (el D.ϖ k kk) ∂D.dk 1 := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  congr 1; funext k
  simp only [Fin.prod_univ_one, Equiv.funUnique_symm_apply, Nat.cast_one, sub_self, Fin.val_zero,
    Nat.cast_zero, mul_zero, zero_mul, zpow_zero, one_mul, uniqueElim_const]
  congr 1; funext kk
  rw [← ev_val f (el D.ϖ k kk)]
  congr 1
  ext i j
  fin_cases i; fin_cases j
  simp [shellElement_val, Matrix.diagonal_mul]

theorem quotientIntegral_mul_const (D : LocalCorrespondence.Ms x) (f : x.G 1 → ℂ) (c : ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun a => f a * c) = LocalCorrespondence.iwasawaIntegral₂ D f * c := by
  rw [integral_glOne_eq_tsum_shells, integral_glOne_eq_tsum_shells, ← tsum_mul_right]
  congr 1; funext k
  exact integral_mul_const c _

def vol (D : LocalCorrespondence.Ms x) (r : ℝ) : ℝ := (D.dk 1).real {kk : RamanujanSelberg.KO x.v 1 | ‖kk.1.val 0 0 - 1‖ ≤ r}

theorem cont_ent : Continuous fun kk : RamanujanSelberg.KO x.v 1 => kk.1.val 0 0 - 1 := by
  have h : Continuous fun kk : RamanujanSelberg.KO x.v 1 => kk.1.val := Units.continuous_val.comp continuous_subtype_val
  exact (h.matrix_elem 0 0).sub continuous_const

theorem vol_pos (D : LocalCorrespondence.Ms x) {r : ℝ} (hr : 0 < r) : vol D r ≠ 0 := by
  have := D.haarK 1
  have hop : IsOpen {kk : RamanujanSelberg.KO x.v 1 | ‖kk.1.val 0 0 - 1‖ < r} := isOpen_lt cont_ent.norm continuous_const
  have h0 : (0 : ENNReal) < D.dk 1 {kk : RamanujanSelberg.KO x.v 1 | ‖kk.1.val 0 0 - 1‖ ≤ r} :=
    lt_of_lt_of_le (hop.measure_pos (D.dk 1) ⟨1, by simpa using hr⟩)
      (measure_mono fun kk (h : ‖kk.1.val 0 0 - 1‖ < r) => h.le)
  exact (ENNReal.toReal_pos h0.ne' (measure_lt_top _ _).ne).ne'

theorem integral_indicator_ball_one (D : LocalCorrespondence.Ms x) {r : ℝ} (hr : r < 1) (b : ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G 1 => if ‖a.val 0 0 - 1‖ ≤ r then b else 0) = (vol D r : ℂ) * b := by
  rw [integral_glOne_eq_tsum_shells, tsum_eq_single 0]
  · have e : ∀ kk : RamanujanSelberg.KO x.v 1, (el D.ϖ 0 kk).val 0 0 = kk.1.val 0 0 := fun kk => by simp [shellElement_val]
    simp only [e]
    have hms : MeasurableSet {kk : RamanujanSelberg.KO x.v 1 | ‖kk.1.val 0 0 - 1‖ ≤ r} :=
      (isClosed_le cont_ent.norm continuous_const).measurableSet
    rw [← Complex.real_smul]
    refine Eq.trans ?_ (integral_indicator_const b hms)
    congr 1
  · intro k hk
    refine integral_eq_zero_of_ae (Eventually.of_forall fun kk => if_neg fun h => hk ?_)
    have h1 := norm_near (lt_of_le_of_lt h hr)
    rw [norm_shellElement, norm_unif D.ϖ D.unif, ← _root_.zpow_mul] at h1
    have := (zpow_eq_one_iff_right₀ (le_of_lt (lt_trans zero_lt_one (qR_gt x))) (qR_gt x).ne').1 h1
    omega

theorem shell_pow (x : LocalCorrespondence.LF) (m : ℕ) (s w : ℂ) :
    (((x.q : ℝ) ^ (-(m : ℤ)) : ℝ) : ℂ) ^ (s + w) =
      (((x.q : ℝ) ^ (-(m : ℤ)) : ℝ) : ℂ) ^ w * ((x.q : ℂ) ^ (-s)) ^ (m : ℤ) := by
  have hq : (0 : ℝ) < x.q := lt_trans zero_lt_one (qR_gt x)
  have hr : (((x.q : ℝ) ^ (-(m : ℤ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zpow_ne_zero _ hq.ne')
  rw [Complex.cpow_add _ _ hr, mul_comm]
  congr 1
  rw [zpow_natCast, Complex.cpow_def_of_ne_zero hr, Complex.cpow_def_of_ne_zero (ArtinGaloisProofs.ResidueCardinalityPowers₂.q_ne x),
    ← Complex.exp_nat_mul, ← Complex.ofReal_log (zpow_nonneg hq.le _), Real.log_zpow,
    ← Complex.natCast_log]
  congr 1
  push_cast
  ring

theorem inUnipotentCenterConjCompact_of_mul_eq {n : ℕ} {t u g : x.G n} (hu : IsUpperUnitriangularLocal u) {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n)
    (h : t⁻¹ * u * g = k * t⁻¹) : InUnipotentCenterConjCompact t g.val := by
  obtain ⟨z, c, hc, rfl⟩ := hk
  refine ⟨u⁻¹, z, c.val, ((ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.UnitriangularSubgroup₄ x n).inv_mem hu : IsUpperUnitriangularLocal u⁻¹), hc.1, ?_⟩
  have hg : g = u⁻¹ * (t * (RamanujanSelberg.blockScalarDiagonal n z * c) * t⁻¹) := by
    rw [show t * (RamanujanSelberg.blockScalarDiagonal n z * c) * t⁻¹ = t * ((RamanujanSelberg.blockScalarDiagonal n z * c) * t⁻¹) by group, ← h]; group
  conv_lhs => rw [hg]
  simp [ArtinGaloisProofs.a5_e1b.scalarMatrix_val_eq_smul, Matrix.mul_assoc]

theorem rpow_inj (x : LocalCorrespondence.LF) (b : ℂ) (hb : b ≠ 0) : Function.Injective fun M : ℕ => (x.q : ℂ) ^ M * b := by
  intro i j h
  have h1 : x.q ^ i = x.q ^ j := by exact_mod_cast mul_right_cancel₀ hb h
  exact Nat.pow_right_injective (ArtinGaloisProofs.ResidueCardinalityPowers₂.q_gt x) h1

theorem exists_far (x : LocalCorrespondence.LF) {P Pd : ℂ → ℂ} {p p' : Polynomial ℂ} (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hP : ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))) (hPd : ∀ s, Pd s = p'.eval ((x.q : ℂ) ^ (-s))) (C : ℝ) :
    ∃ s : ℂ, s.re < C ∧ P (1 / 2 + s) ≠ 0 ∧ Pd (1 - (1 / 2 + s)) ≠ 0 := by
  have hq := ArtinGaloisProofs.ResidueCardinalityPowers₂.q_ne x
  set b : ℂ := (x.q : ℂ) ^ (-(1 / 2) : ℂ) with hb
  have hb0 : b ≠ 0 := by simp [hb, Complex.cpow_eq_zero_iff, hq]
  have f1 : {M : ℕ | p.eval ((x.q : ℂ) ^ M * b) = 0}.Finite :=
    (Polynomial.finite_setOf_isRoot hp).preimage (rpow_inj x b hb0).injOn
  have i2 : Function.Injective fun M : ℕ => ((x.q : ℂ) ^ M)⁻¹ * b := fun i j h => by
    have h1 := inv_inj.1 (mul_right_cancel₀ hb0 h)
    exact Nat.pow_right_injective (ArtinGaloisProofs.ResidueCardinalityPowers₂.q_gt x) (by exact_mod_cast h1)
  have f2 : {M : ℕ | p'.eval (((x.q : ℂ) ^ M)⁻¹ * b) = 0}.Finite :=
    (Polynomial.finite_setOf_isRoot hp').preimage i2.injOn
  obtain ⟨M, hM⟩ := ((f1.union f2).union (Set.finite_le_nat ⌈|C|⌉₊)).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hM
  obtain ⟨⟨h1, h2⟩, h3⟩ := hM
  refine ⟨-(M : ℂ), ?_, ?_, ?_⟩
  · have h4 : (⌈|C|⌉₊ : ℝ) < M := by exact_mod_cast h3
    have := Nat.le_ceil |C|
    have := neg_abs_le C
    simp; linarith
  · rw [hP, show -(1 / 2 + -(M : ℂ)) = (M : ℂ) + -(1 / 2) by ring, Complex.cpow_add _ _ hq, Complex.cpow_natCast]
    exact h1
  · rw [hPd, show -(1 - (1 / 2 + -(M : ℂ))) = -(M : ℂ) + -(1 / 2) by ring, Complex.cpow_add _ _ hq,
      Complex.cpow_neg, Complex.cpow_natCast]
    exact h2

end ArtinGaloisProofs.ResidueCardinalityPowers₂
