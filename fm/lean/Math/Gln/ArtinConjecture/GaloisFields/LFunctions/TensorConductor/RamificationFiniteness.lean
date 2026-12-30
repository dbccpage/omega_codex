import Gln.ArtinConjecture.GaloisFields.LFunctions.TensorConductor.ArtinConductorBound
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.TensorProductConductor

variable {x : LF}

lemma q_gt_one (x : LF) : (1 : ℝ) < x.q := by
  have h1 : x.q ≠ 1 := by
    unfold LF.q
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact x.v.isPrime.ne_top
  have h0 : x.q ≠ 0 := by
    unfold LF.q
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  exact_mod_cast (by omega : 1 < x.q)

lemma norm_zpow {a : ArtinMapFamily} (ha : IsArt a) (c : x.K) (hc : c ≠ 0) : ∃ j : ℤ, ‖c‖ = (x.q : ℝ) ^ j := by
  obtain ⟨w, hw⟩ := (ha x).1 (Units.mk0 c hc)
  refine ⟨deg w, ?_⟩
  have h := (ha x).2.1 w
  rw [hw] at h
  simpa using h

lemma exists_small {a : ArtinMapFamily} (ha : IsArt a) (Φ : x.W) (hΦ : deg Φ = -1) : ∃ π : x.K, π ≠ 0 ∧ ‖π‖ < 1 := by
  refine ⟨(a x Φ : x.K), Units.ne_zero _, ?_⟩
  rw [(ha x).2.1 Φ, hΦ, zpow_neg_one]
  exact inv_lt_one_of_one_lt₀ (q_gt_one x)

abbrev nontriviallyNormedFieldStructure (π : x.K) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) : NontriviallyNormedField x.K :=
  NontriviallyNormedField.ofNormNeOne ⟨π, h0, h1.ne⟩

lemma exists_abs_pow_factorial_eq_zpow {a : ArtinMapFamily} (ha : IsArt a) (π : x.K) (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
    (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] (y : L) (hy : y ≠ 0) :
    ∃ e : ℤ, WeilDeligneDictionary.closureAbs x (y : x.Kb) ^ (Module.finrank x.K L).factorial = (x.q : ℝ) ^ e := by
  let := nontriviallyNormedFieldStructure π h0 h1
  have hint : IsIntegral x.K (y : x.Kb) := Algebra.IsIntegral.isIntegral _
  have hr : 0 < (minpoly x.K (y : x.Kb)).natDegree := minpoly.natDegree_pos hint
  have hrd : (minpoly x.K (y : x.Kb)).natDegree ≤ Module.finrank x.K L := by
    rw [← IntermediateField.minpoly_eq]
    exact minpoly.natDegree_le y
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hr hrd
  have hy' : (y : x.Kb) ≠ 0 := by simpa using hy
  obtain ⟨j, hj⟩ := norm_zpow ha _ (minpoly.coeff_zero_ne_zero hint hy')
  have hs := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow x.K x.Kb (y : x.Kb)
  refine ⟨j * t, ?_⟩
  have hq : (0:ℝ) < x.q := by linarith [q_gt_one x]
  show spectralNorm x.K x.Kb (y : x.Kb) ^ _ = _
  rw [hs, hj, ht, ← Real.rpow_intCast (x.q : ℝ) j, ← Real.rpow_mul hq.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le, ← Real.rpow_intCast]
  congr 1
  have : ((minpoly x.K (y : x.Kb)).natDegree : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp

lemma exists_unif {a : ArtinMapFamily} (ha : IsArt a) (π : x.K) (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
    (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] :
    ∃ ϖ : L, WeilDeligneDictionary.closureAbs x ϖ < 1 ∧ ∀ y : L, WeilDeligneDictionary.closureAbs x y < 1 → WeilDeligneDictionary.closureAbs x y ≤ WeilDeligneDictionary.closureAbs x ϖ := by
  set D := (Module.finrank x.K L).factorial with hDdef
  have hD : 0 < D := Nat.factorial_pos _
  have hq := q_gt_one x
  let P : ℤ → Prop := fun e => ∃ y : L, y ≠ 0 ∧ WeilDeligneDictionary.closureAbs x y < 1 ∧ WeilDeligneDictionary.closureAbs x y ^ D = (x.q : ℝ) ^ e
  have hbdd : ∃ b, ∀ e, P e → e ≤ b := by
    refine ⟨0, fun e ⟨y, _, hy1, hy2⟩ => ?_⟩
    have hlt : (x.q : ℝ) ^ e < 1 := by
      rw [← hy2]
      exact pow_lt_one₀ (spectralNorm_nonneg _) hy1 hD.ne'
    by_contra hc
    push Not at hc
    have := one_le_zpow₀ hq.le hc.le
    linarith
  have hinh : ∃ e, P e := by
    let y : L := algebraMap x.K L π
    have hy0 : y ≠ 0 := by simpa [y] using h0
    have hyabs : WeilDeligneDictionary.closureAbs x (y : x.Kb) = ‖π‖ := spectralNorm_extends π
    obtain ⟨e, he⟩ := exists_abs_pow_factorial_eq_zpow ha π h0 h1 L y hy0
    exact ⟨e, y, hy0, hyabs ▸ h1, he⟩
  obtain ⟨e0, ⟨ϖ, -, hϖ1, hϖe⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd hinh
  refine ⟨ϖ, hϖ1, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    show spectralNorm x.K x.Kb ((0 : L) : x.Kb) ≤ _
    rw [ZeroMemClass.coe_zero, spectralNorm_zero]
    exact spectralNorm_nonneg _
  · obtain ⟨e, he⟩ := exists_abs_pow_factorial_eq_zpow ha π h0 h1 L y hy0
    have hle : e ≤ e0 := hmax e ⟨y, hy0, hy, he⟩
    have hp : WeilDeligneDictionary.closureAbs x y ^ D ≤ WeilDeligneDictionary.closureAbs x ϖ ^ D := by
      rw [he, hϖe]
      exact zpow_le_zpow_right₀ hq.le hle
    exact (pow_le_pow_iff_left₀ (spectralNorm_nonneg _) (spectralNorm_nonneg _) hD.ne').1 hp

lemma ram_anti (L : IntermediateField x.K x.Kb) {i j : ℕ} (hij : i ≤ j) {σ : L ≃ₐ[x.K] L}
    (h : σ ∈ WeilDeligneDictionary.ramGroup L j) : σ ∈ WeilDeligneDictionary.ramGroup L i := fun z ϖ h1 h2 h3 =>
  (h z ϖ h1 h2 h3).trans (pow_le_pow_of_le_one (spectralNorm_nonneg _) h2.le (by omega))

lemma not_mem_ram {a : ArtinMapFamily} (ha : IsArt a) (π : x.K) (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
    (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] (σ : L ≃ₐ[x.K] L) (hσ : σ ≠ 1) :
    ∃ i, σ ∉ WeilDeligneDictionary.ramGroup L i := by
  let := nontriviallyNormedFieldStructure π h0 h1
  obtain ⟨ϖ, hϖ1, hϖmax⟩ := exists_unif ha π h0 h1 L
  obtain ⟨z, hz⟩ : ∃ z : L, σ z ≠ z := by
    by_contra hc
    push Not at hc
    exact hσ (AlgEquiv.ext fun z => by simpa using hc z)
  set A := WeilDeligneDictionary.closureAbs x (z : x.Kb) with hA
  have hA0 : 0 ≤ A := spectralNorm_nonneg _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / (A + 1) by positivity) h1
  set c : L := algebraMap x.K L (π ^ N) with hc
  have hmul : ∀ t : L, WeilDeligneDictionary.closureAbs x ((c * t : L) : x.Kb) = ‖π‖ ^ N * WeilDeligneDictionary.closureAbs x (t : x.Kb) := by
    intro t
    show spectralNorm x.K x.Kb _ = _
    rw [IntermediateField.coe_mul, ← spectralAlgNorm_def, spectralAlgNorm_mul, spectralAlgNorm_def,
      spectralAlgNorm_def]
    congr 1
    rw [show ((c : L) : x.Kb) = algebraMap x.K x.Kb (π ^ N) from rfl, spectralNorm_extends, norm_pow]
  have hz'1 : WeilDeligneDictionary.closureAbs x ((c * z : L) : x.Kb) ≤ 1 := by
    rw [hmul]
    have h2 : ‖π‖ ^ N * A ≤ 1 / (A + 1) * A := mul_le_mul_of_nonneg_right hN.le hA0
    have h3 : 1 / (A + 1) * A ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith
    linarith
  have hdiff : σ (c * z) - c * z = c * (σ z - z) := by
    rw [map_mul, hc, AlgEquiv.commutes, mul_sub]
  have hpos : 0 < WeilDeligneDictionary.closureAbs x ((σ (c * z) - c * z : L) : x.Kb) := by
    rw [hdiff, hmul]
    apply mul_pos (pow_pos (norm_pos_iff.2 h0) _)
    have hne : ((σ z - z : L) : x.Kb) ≠ 0 := by
      intro h
      apply hz
      have : σ z - z = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 this
    exact spectralNorm_zero_lt hne (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hpos hϖ1
  refine ⟨i, fun hmem => ?_⟩
  have h4 := hmem (c * z) ϖ hz'1 hϖ1 hϖmax
  have h5 : WeilDeligneDictionary.closureAbs x ϖ ^ (i + 1) ≤ WeilDeligneDictionary.closureAbs x ϖ ^ i :=
    pow_le_pow_of_le_one (spectralNorm_nonneg _) hϖ1.le (Nat.le_succ i)
  linarith

lemma ramFin_ex {a : ArtinMapFamily} (ha : IsArt a) (Φ : x.W) (hΦ : deg Φ = -1)
    (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] : ∃ N, RamFin L N := by
  classical
  obtain ⟨π, h0, h1⟩ := exists_small ha Φ hΦ
  have hex : ∀ σ : L ≃ₐ[x.K] L, ∃ i, σ ≠ 1 → σ ∉ WeilDeligneDictionary.ramGroup L i := fun σ => by
    by_cases hσ : σ = 1
    · exact ⟨0, fun h => (h hσ).elim⟩
    · obtain ⟨i, hi⟩ := not_mem_ram ha π h0 h1 L σ hσ
      exact ⟨i, fun _ => hi⟩
  choose f hf using hex
  have : Fintype (L ≃ₐ[x.K] L) := AlgEquiv.fintype x.K L
  refine ⟨Finset.univ.sup f, fun i hi w hw z hz => ?_⟩
  obtain ⟨-, σ, hσ, hσw⟩ := hw
  have h1 : σ = 1 := by
    by_contra hne
    exact hf σ hne (ram_anti L ((Finset.le_sup (Finset.mem_univ σ)).trans hi) hσ)
  have h2 := hσw ⟨z, hz⟩
  rw [h1] at h2
  simpa using h2.symm

end ArtinGaloisProofs.TensorProductConductor
