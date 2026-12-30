import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsExponentBounds
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
open SymmetricPowerDeduction (RI)
structure WeakAdmissibleDatum {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (χ : Fin n → 𝕜 → ℂ) (ν : Fin n → ℝ) (P : Submodule ℂ (G 𝕜 n → ℂ))
    (S : Subgroup (G 𝕜 n)) : Prop where
  qc : ∀ a, IsQuasiCharacter₂ (χ a)
  le : P ≤ PrincipalSeriesSubmodule₂ χ
  gk : IsGK P
  sK : S ≤ MaximalCompactGL 𝕜 n
  sc : CompactSpace S
  db : ∀ f ∈ P, ∀ f₀ ∈ P, ∀ v, Continuous v → Eqv (fun a x => (χ a x)⁻¹) v → (∀ k ∈ MaximalCompactGL 𝕜 n, v k = conj (f₀ k)) →
    ∃ C : ℝ, ∀ x y, ‖∫ s : S, f (s * x) * v (s * y) ∂hm _‖ ≤ C * ∫ s : S, ph ν (s.1 * x) * ph (-ν) (s.1 * y) ∂hm _
theorem ua_of_adm {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {ν P S} (A : Adm χ ν P S) : WeakAdmissibleDatum χ ν P S :=
  ⟨A.qc, A.le, A.gk, A.sK, A.sc, A.db⟩
theorem uaR (hE : Ext ℝ) (hI : LocalHarmonicAnalysis.Lr.Inv ℝ) {n : ℕ} (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ)
    (hd : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    ∃ S, WeakAdmissibleDatum (realInducingCharacter β a ε) (fun i => (a (β.blk i)).2) (realStandardModule β a ε) S := by
  let o : ∀ i, Fin (a i).1.dim ≃o β.B i := fun i => monoEquivOfFin _ (hd i)
  have qc : ∀ b, IsQuasiCharacter₂ (realInducingCharacter β a ε b) := fun b => by
    obtain ⟨i, b, rfl⟩ := ex_o o b
    rw [realInducingCharacter_block]; exact isQuasiCharacter_blockCharacter _ _ _
  have gk : IsGK (realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
  refine ⟨SL ℝ o, qc, CM.std_le β a ε, gk, ?_, inferInstance,
    exists_norm_integral_SL_le_ph o hE hI qc (C := fun i => FourierConditionSubmodule _ (kE (a i).1)) (fun i => ?_) gk fun f hf =>
      stage2 o (fun b => (qc b).one) (fun _ => lft_FS _) (CM.std_le β a ε hf) (std_sl a ε o hf)⟩
  · rintro _ ⟨s, rfl⟩; exact lev_K fun i => (s i).2
  · simp only [realInducingCharacter_block, blk_o]; exact tbE hE _ _
end InducedModule.LanglandsExponentBounds
end
end
section
open Matrix MeasureTheory Finset
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LanglandsExponentBounds
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ}
theorem re_mul_conjTranspose_diag (M : Matrix (Fin n) (Fin n) 𝕜) (a) : RCLike.re ((M * Mᴴ) a a) = ∑ c, ‖M a c‖ ^ 2 := by
  rw [mul_apply, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [conjTranspose_apply, ← starRingEnd_apply, RCLike.mul_conj]
  norm_cast
theorem re_conjTranspose_mul_diag (M : Matrix (Fin n) (Fin n) 𝕜) (c) : RCLike.re ((Mᴴ * M) c c) = ∑ r, ‖M r c‖ ^ 2 := by
  rw [mul_apply, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [conjTranspose_apply, ← starRingEnd_apply, RCLike.conj_mul]
  norm_cast
theorem kRow {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : ∑ c, ‖k.val a c‖ ^ 2 = 1 := by
  rw [← re_mul_conjTranspose_diag, LocalHarmonicAnalysis.Lr.B.K_mul hk]; simp
theorem kCol {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (c) : ∑ r, ‖k.val r c‖ ^ 2 = 1 := by
  rw [← re_conjTranspose_mul_diag, mem_unitaryMaximalCompact.1 hk]; simp
theorem det_K {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : ‖k.val.det‖ = 1 := by
  have h := congrArg det (mem_unitaryMaximalCompact.1 hk)
  rw [det_mul, det_conjTranspose, det_one, ← starRingEnd_apply, RCLike.conj_mul] at h
  have h2 : ‖k.val.det‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg k.val.det]
theorem at_inv {t : ℝ} (h : 0 < t) :
    ((at' 𝕜 n j t)⁻¹).val = diagonal fun a => if a.val < j then (t : 𝕜)⁻¹ else 1 := by
  rw [at', dif_neg h.ne']; rfl
theorem dI_mul_at_le_one {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (a) :
    dI (k * at' 𝕜 n j t) a ≤ 1 := by
  obtain ⟨k', hk', hb, e⟩ := (iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose_spec
  show ‖(iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose.val a a‖ ≤ 1
  set b := (iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose
  have G : (k * at' 𝕜 n j t).val * (k * at' 𝕜 n j t).valᴴ = b.val * 1 * b.valᴴ := by
    rw [e]; exact LocalHarmonicAnalysis.Lr.B.gram_mul_maximalCompact b hk'
  have h1 : ‖b.val a a‖ ^ 2 ≤ ∑ c, ‖b.val a c‖ ^ 2 := single_le_sum (f := fun c => ‖b.val a c‖ ^ 2) (fun c _ => by positivity) (mem_univ a)
  have h2 : ∑ c, ‖b.val a c‖ ^ 2 = ∑ c, ‖(k * at' 𝕜 n j t).val a c‖ ^ 2 := by
    rw [← re_mul_conjTranspose_diag, ← re_mul_conjTranspose_diag, G, Matrix.mul_one]
  have h3 : ∑ c, ‖(k * at' 𝕜 n j t).val a c‖ ^ 2 ≤ ∑ c, ‖k.val a c‖ ^ 2 := by
    refine sum_le_sum fun c _ => ?_
    have E : (k * at' 𝕜 n j t).val a c = k.val a c * (if c.val < j then (t : 𝕜) else 1) := by
      rw [Units.val_mul, at_val t0]; exact mul_diagonal _ _ _ _
    rw [E, norm_mul, mul_pow]
    have : ‖(if c.val < j then (t : 𝕜) else 1)‖ ^ 2 ≤ 1 := by
      split_ifs
      · rw [RCLike.norm_ofReal, abs_of_pos t0]; nlinarith
      · simp
    nlinarith [sq_nonneg ‖k.val a c‖]
  have := kRow hk a
  nlinarith [norm_nonneg (b.val a a)]
theorem le_dI_mul_at {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (a) :
    t ≤ dI (k * at' 𝕜 n j t) a := by
  obtain ⟨k', hk', hb, e⟩ := (iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose_spec
  show t ≤ ‖(iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose.val a a‖
  set b := (iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose
  set g := k * at' 𝕜 n j t
  have e2 : b⁻¹ = k' * g⁻¹ := by rw [e, _root_.mul_inv_rev, mul_inv_cancel_left]
  have G : (b⁻¹).valᴴ * (b⁻¹).val = (g⁻¹).valᴴ * (g⁻¹).val := by
    rw [e2, Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k'.valᴴ, mem_unitaryMaximalCompact.1 hk',
      Matrix.one_mul]
  have h1 : ‖(b⁻¹).val a a‖ ^ 2 ≤ ∑ r, ‖(b⁻¹).val r a‖ ^ 2 := single_le_sum (f := fun r => ‖(b⁻¹).val r a‖ ^ 2) (fun c _ => by positivity) (mem_univ a)
  have h2 : ∑ r, ‖(b⁻¹).val r a‖ ^ 2 = ∑ r, ‖(g⁻¹).val r a‖ ^ 2 := by rw [← re_conjTranspose_mul_diag, ← re_conjTranspose_mul_diag, G]
  have h3 : ∑ r, ‖(g⁻¹).val r a‖ ^ 2 ≤ ∑ r, (t⁻¹) ^ 2 * ‖(k⁻¹).val r a‖ ^ 2 := by
    refine sum_le_sum fun r _ => ?_
    have E : (g⁻¹).val r a = (if r.val < j then (t : 𝕜)⁻¹ else 1) * (k⁻¹).val r a := by
      rw [show g⁻¹ = (at' 𝕜 n j t)⁻¹ * k⁻¹ from _root_.mul_inv_rev _ _, Units.val_mul, at_inv t0]
      exact diagonal_mul _ _ _ _
    rw [E, norm_mul, mul_pow]
    have : ‖(if r.val < j then (t : 𝕜)⁻¹ else 1)‖ ^ 2 ≤ t⁻¹ ^ 2 := by
      have : 1 ≤ t⁻¹ := one_le_inv₀ t0 |>.2 t1
      split_ifs
      · rw [norm_inv, RCLike.norm_ofReal, abs_of_pos t0]
      · rw [norm_one, one_pow]; nlinarith
    nlinarith [sq_nonneg ‖(k⁻¹).val r a‖]
  rw [← mul_sum, kCol (inv_mem hk) a, mul_one] at h3
  rw [(tri_inv hb).2 a, norm_inv] at h1
  have p := norm_pos_iff.2 (tri_ne hb a)
  have q : (‖b.val a a‖⁻¹) ^ 2 ≤ t⁻¹ ^ 2 := by linarith
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 q
  exact (inv_le_inv₀ p t0).1 this
theorem prod_dI_mul_at_eq_pow {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) {t : ℝ} (t0 : 0 < t) (hj : j ≤ n) :
    ∏ a, dI (k * at' 𝕜 n j t) a = t ^ j := by
  obtain ⟨k', hk', hb, e⟩ := (iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose_spec
  show ∏ a, ‖(iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose.val a a‖ = t ^ j
  set b := (iwasawa_decomposition₂ (k * at' 𝕜 n j t)).choose
  have h1 : ‖(k * at' 𝕜 n j t).val.det‖ = ‖b.val.det‖ := by
    rw [e, Units.val_mul, det_mul, norm_mul, det_K hk', mul_one]
  rw [← norm_prod, ← tri_det hb, ← h1, Units.val_mul, det_mul, norm_mul, det_K hk, one_mul, at_val t0, det_diagonal,
    norm_prod, prod_congr rfl (g := fun a : Fin n => if a.val < j then t else 1) (fun a _ => by
      split_ifs <;> simp [abs_of_pos t0]), prod_ite, prod_const, prod_const_one, mul_one, Fin.card_filter_val_lt,
    min_eq_right hj]
theorem lin (ν ℓ : Fin n → ℝ) (L lo hi : ℝ) (hL : ∀ a, L ≤ ℓ a ∧ ℓ a ≤ 0) (hs : ∑ a, ℓ a = j * L)
    (hν : ∀ a, lo ≤ ν a ∧ ν a ≤ hi) :
    j * hi * L ≤ ∑ a, ν a * ℓ a ∧ (∑ a, ν a - (n - j) * lo) * L ≤ ∑ a, ν a * ℓ a := by
  constructor
  · calc (j : ℝ) * hi * L = ∑ a, hi * ℓ a := by rw [← mul_sum, hs]; ring
      _ ≤ ∑ a, ν a * ℓ a := sum_le_sum fun a _ => by nlinarith [hL a, hν a]
  · have h : ∑ a, lo * (ℓ a - L) ≤ ∑ a, ν a * (ℓ a - L) := sum_le_sum fun a _ => by nlinarith [hL a, hν a]
    have e1 : ∑ a, lo * (ℓ a - L) = lo * (j * L - n * L) := by
      rw [← mul_sum, sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : ∑ a, ν a * (ℓ a - L) = ∑ a, ν a * ℓ a - (∑ a, ν a) * L := by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
    rw [e1, e2] at h
    nlinarith
theorem ph_neg_le_rpow_mul_ph_zero {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (hj : j ≤ n)
    (ν : Fin n → ℝ) {c : ℝ} (hc : ∀ (ℓ : Fin n → ℝ) (L : ℝ), L ≤ 0 → (∀ a, L ≤ ℓ a ∧ ℓ a ≤ 0) → ∑ a, ℓ a = j * L →
      c * L ≤ ∑ a, ν a * ℓ a) :
    ph (-ν) (k * at' 𝕜 n j t) ≤ t ^ (-(dk 𝕜 * c)) * ph 0 (k * at' 𝕜 n j t) := by
  set g := k * at' 𝕜 n j t
  have hl : ∀ a, Real.log t ≤ Real.log (dI g a) ∧ Real.log (dI g a) ≤ 0 := fun a =>
    ⟨Real.log_le_log t0 (le_dI_mul_at hk t0 t1 a), Real.log_nonpos (iwasawaDiag_pos g a).le (dI_mul_at_le_one hk t0 t1 a)⟩
  have hs : ∑ a, Real.log (dI g a) = j * Real.log t := by
    rw [← Real.log_prod (fun a _ => (iwasawaDiag_pos g a).ne'), prod_dI_mul_at_eq_pow hk t0 hj, Real.log_pow]
  have H := hc _ _ (Real.log_nonpos t0.le t1) hl hs
  have e1 : ph (-ν) g = ph 0 g * ∏ a, dI g a ^ (-(dk 𝕜 * ν a)) := by
    rw [ph, ph, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_add (iwasawaDiag_pos g a)]; congr 1; simp only [Pi.neg_apply, Pi.zero_apply]; ring
  have e2 : ∏ a, dI g a ^ (-(dk 𝕜 * ν a)) = Real.exp (-(dk 𝕜) * ∑ a, ν a * Real.log (dI g a)) := by
    rw [mul_sum, Real.exp_sum]
    refine prod_congr rfl fun a _ => ?_
    rw [Real.rpow_def_of_pos (iwasawaDiag_pos g a)]; congr 1; ring
  have e3 : t ^ (-(dk 𝕜 * c)) = Real.exp (-(dk 𝕜) * (c * Real.log t)) := by
    rw [Real.rpow_def_of_pos t0]; congr 1; ring
  rw [e1, e3, e2, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left H
    (neg_nonpos.2 (Nat.cast_nonneg _)))) (sphericalFunction_pos _ _).le
end InducedModule.LanglandsExponentBounds
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LanglandsExponentBounds
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ}
def ExponentLowerBound (n j : ℕ) (ν : Fin n → ℝ) (c : ℝ) : Prop := ∀ (ℓ : Fin n → ℝ) (L : ℝ), L ≤ 0 → (∀ a, L ≤ ℓ a ∧ ℓ a ≤ 0) →
  ∑ a, ℓ a = j * L → c * L ≤ ∑ a, ν a * ℓ a
theorem upU (hE : Ext 𝕜) (hM : Mon 𝕜) (hG : GK 𝕜) {μ : Measure (LowerLeftBlockIndex n j → 𝕜)} [μ.IsAddHaarMeasure] {c' : ℝ}
    (hB : CompactUnipotentIntegralFormula μ c') (hj : j ≤ n) {ν : Fin n → ℝ} {c : ℝ} (hc : ExponentLowerBound n j ν c) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) :
    ∃ D, ∀ t : ℝ, 0 < t → t ≤ 1 → ∫ k : MaximalCompactGL 𝕜 n, ph ν k.1 * ph (-ν) (k.1 * at' 𝕜 n j t) ∂hm _ ≤
      D * t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - c - n * n * ε)) := by
  obtain ⟨D, hD⟩ := upper hE hM hG hB (ν := fun _ => (0 : ℝ)) (fun _ _ _ => le_rfl) e0 e1
  have pc := continuous_ph (n := n) hE
  have pk : ∀ k ∈ MaximalCompactGL 𝕜 n, ∀ ν : Fin n → ℝ, ph ν k = 1 := fun k hk ν => by
    simpa [sphericalFunction_one hE] using ph_mul_maximalCompact hE ν 1 hk
  refine ⟨D, fun t t0 t1 => ?_⟩
  have h := hD t t0 t1
  have z : (-fun _ : Fin n => (0 : ℝ)) = 0 := by funext; simp
  have s0 : sj j (fun _ : Fin n => (0 : ℝ)) = 0 := by simp [sj]
  rw [z, s0] at h
  calc ∫ k : MaximalCompactGL 𝕜 n, ph ν k.1 * ph (-ν) (k.1 * at' 𝕜 n j t) ∂hm _
      ≤ ∫ k : MaximalCompactGL 𝕜 n, t ^ (-(dk 𝕜 * c)) * (ph (fun _ => (0 : ℝ)) k.1 * ph 0 (k.1 * at' 𝕜 n j t)) ∂hm _ := by
        refine integral_mono (integrable_of_continuous_compactSpace _ (by fun_prop)) (integrable_of_continuous_compactSpace _ (by fun_prop)) fun k => ?_
        simp only
        rw [pk _ k.2, pk _ k.2, one_mul, one_mul]
        exact ph_neg_le_rpow_mul_ph_zero k.2 t0 t1 hj ν hc
    _ = t ^ (-(dk 𝕜 * c)) * ∫ k : MaximalCompactGL 𝕜 n, ph (fun _ => (0 : ℝ)) k.1 * ph 0 (k.1 * at' 𝕜 n j t) ∂hm _ :=
        integral_const_mul _ _
    _ ≤ t ^ (-(dk 𝕜 * c)) * (D * t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - 0 - n * n * ε))) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg t0.le _)
    _ = D * t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - c - n * n * ε)) := by
        rw [mul_left_comm, ← Real.rpow_add t0]; congr 2; ring
end InducedModule.LanglandsExponentBounds
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LanglandsExponentBounds
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ χ' : Fin n → 𝕜 → ℂ} {ν ν' : Fin n → ℝ}
  {P P' : Submodule ℂ (G 𝕜 n → ℂ)} {S S' : Subgroup (G 𝕜 n)}
theorem fcU (A : WeakAdmissibleDatum χ ν P S) {f} (h : f ∈ P) : Continuous f := continuous_of_smoothG₄ (A.le h).1
theorem feU (A : WeakAdmissibleDatum χ ν P S) {f} (h : f ∈ P) : Eqv χ f := (A.le h).2.2
theorem exists_xt_of_ua (hE : Ext 𝕜) (A : WeakAdmissibleDatum χ ν P S) {f₀} (h : f₀ ∈ P) : ∃ v, ExtendsConj χ f₀ v := by
  obtain ⟨v, a, b, c, -⟩ := (hE n).2.2 (fun a x => (χ a x)⁻¹) (fun g => conj (f₀ g)) (fun a => qc_inv (A.qc a))
    fun t ht tt k hk => by
      rw [feU A h t k tt, map_mul, cB, map_prod]
      congr 1
      refine prod_congr rfl fun a _ => ?_
      rw [tri_K ht tt, Complex.inv_def, Complex.normSq_eq_norm_sq, (A.qc a).un _ (tri_K ht tt a)]; simp
  exact ⟨v, c (Complex.continuous_conj.comp (fcU A h)), a, b⟩
theorem pr_inv_eq_integral_KK (hI : LocalHarmonicAnalysis.Lr.Inv 𝕜) (A : WeakAdmissibleDatum χ ν P S) {f₀ v f} (x : ExtendsConj χ f₀ v) (h : f ∈ P) (g) :
    LocalHarmonicAnalysis.Lr.pr f₀ f g⁻¹ = ∫ k : MaximalCompactGL 𝕜 n, f k * v (k * g) ∂hm _ := by
  have := fcU A h; have := x.c
  have := hI n _ (by fun_prop) (inDualPrincipalSeries_of_eqv_inv A.qc (feU A h) x.e g⁻¹ 1) g
  simp only [mul_inv_cancel_right, mul_one] at this
  rw [this, LocalHarmonicAnalysis.Lr.pr]
  congr 1; funext k; rw [x.k k k.2, mul_comm]
variable (hE : Ext 𝕜) (hM : Mon 𝕜) (hG : GK 𝕜) (hP : Psi 𝕜) (hI : LocalHarmonicAnalysis.Lr.Inv 𝕜)
include hE hM hG hP hI in
theorem sj_le_of_exponentLowerBound (hB : Big 𝕜) (A : Adm χ ν P S) (A' : WeakAdmissibleDatum χ' ν' P' S') {f₀ f₀'} (h0 : f₀ ∈ P) (h0' : f₀' ∈ P')
    (h1 : f₀ ≠ 0) (lk : ∀ f ∈ P, ∃ f' ∈ P', LocalHarmonicAnalysis.Lr.pr f₀ f = LocalHarmonicAnalysis.Lr.pr f₀' f') (b : Brk ν j) {cc : ℝ}
    (hcc : ExponentLowerBound n j ν' cc) : sj j ν ≤ cc := by
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, f₀ k ≠ 0 := by
    by_contra! z
    refine h1 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A h0 b k hb, z k hk, mul_zero]; rfl
  have tr : ∀ a f : G 𝕜 n → ℂ, LocalHarmonicAnalysis.Lr.pr (rt k0 a) f = fun g => LocalHarmonicAnalysis.Lr.pr a f (k0⁻¹ * g) := fun a f => funext fun g => by
    have := integral_mul_right_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k => conj (a k) * f (k * (k0⁻¹ * g))) ⟨k0, hk⟩
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left] at this
    exact this
  have g0 := (A.gk _ h0).2.2.1 k0 hk
  have g0' := (A'.gk _ h0').2.2.1 k0 hk
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := hB n j μ inferInstance
  have hc : CompactUnipotentIntegralFormula μ c := fun F a b => (hc F a b).2
  obtain ⟨v, x⟩ := ex_v hE A g0
  obtain ⟨v', x'⟩ := exists_xt_of_ua hE A' g0'
  obtain ⟨f, hf, nz⟩ := exists_intertwining_integral_ne_zero hE hM hG hP μ A b g0 x (by simpa [rt] using h2)
  obtain ⟨f', hf', e⟩ := lk f hf
  have E : ∀ g, ∫ k : MaximalCompactGL 𝕜 n, f k * v (k * g) ∂hm _ = ∫ k : MaximalCompactGL 𝕜 n, f' k * v' (k * g) ∂hm _ := fun g => by
    rw [← coefficient_inv_eq_integral_compact hI A x hf, ← pr_inv_eq_integral_KK hI A' x' hf', tr, tr, e]
  obtain ⟨C, db⟩ := exists_dominating_bound hE A b g0 x hf
  have L := lim hE hM hG μ A.anti b (fc A hf) x.c db
  have F := fun t (ht : 0 < t) => form hc (fc A hf) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hf) x.e) ht fun y => x.e _ y (at_tri ht)
  by_contra! lt
  have := A'.sc
  obtain ⟨C', hC⟩ := A'.db f' hf' _ g0' v' x'.c x'.e x'.k
  have hC := dbH hE A'.sK (fcU A' hf') x'.c hC 1
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ n * n * ε < sj j ν - cc := by
    have : ∀ᶠ ε : ℝ in 𝓝 0, n * n * ε < sj j ν - cc :=
      Continuous.continuousAt (by fun_prop) |>.eventually_lt continuousAt_const (by simpa using lt)
    exact (eventually_mem_nhdsWithin.and (((eventually_le_nhds one_pos).and this).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  obtain ⟨D, hD⟩ := upU hE hM hG hc b.1 hcc e0 e1
  set δ := dk 𝕜 * (sj j ν - cc - n * n * ε)
  have d0 : 0 < δ := mul_pos (by exact_mod_cast realDegree_pos₁₁) (by linarith)
  have t0 : Tendsto (fun t : ℝ => |C'| * D * t ^ δ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow d0.ne'] using (((Real.continuousAt_rpow_const 0 δ (.inr d0.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (|C'| * D))
  refine absurd (le_of_tendsto_of_tendsto ((L 1).2.norm.const_mul c) t0 ?_) (not_le.2 (mul_pos c0 (norm_pos_iff.2 nz)))
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  have a := (hC (at' 𝕜 n j t)).trans (mul_le_mul_of_nonneg_left (by simpa using hD t ht.1 ht.2) (abs_nonneg _))
  simp only [mul_one] at a
  rw [← E, ← mul_one (at' 𝕜 n j t), F t ht.1, norm_mul, norm_mul, nrm A b ht.1, Complex.norm_real,
    Real.norm_of_nonneg c0.le, show dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - cc - n * n * ε) =
      δ + dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν) by simp only [δ]; ring, Real.rpow_add ht.1] at a
  refine le_of_mul_le_mul_right (a := t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν))) ?_
    (Real.rpow_pos_of_pos ht.1 _)
  linarith
end InducedModule.LanglandsExponentBounds
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LanglandsExponentBounds
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
theorem break_card_of_antitone {n : ℕ} (w : Fin n → ℝ) (aw : Antitone w) (p : ℝ → Prop) [DecidablePred p] (hp : ∀ x y, x ≤ y → p x → p y) :
    Brk w #{c | p (w c)} ∧ ∀ c : Fin n, c.val < #{c | p (w c)} ↔ p (w c) := by
  have hj : ∀ c : Fin n, c.val < #{c | p (w c)} ↔ p (w c) := fun c =>
    Fin.lt_card_filter_univ_iff_apply_of_imp _ fun x y l hx => hp _ _ (aw l) hx
  refine ⟨⟨by simpa using card_filter_le (univ : Finset (Fin n)) _, fun x y h1 h2 => ?_⟩, hj⟩
  by_contra! h
  exact (not_lt.2 h2) ((hj y).2 (hp _ _ h ((hj x).1 h1)))
theorem card_lt {n j : ℕ} (hj : j ≤ n) : #{c : Fin n | c.val < j} = j := by
  rw [Fin.card_filter_val_lt, min_eq_right hj]
theorem comb {n : ℕ} (w : Fin n → ℝ) (aw : Antitone w) (S lo hi : ℝ)
    (H : ∀ j, Brk w j → sj j w ≤ j * hi ∧ sj j w ≤ S - (n - j) * lo) (hS : S = ∑ c, w c) (x : Fin n) :
    lo ≤ w x ∧ w x ≤ hi := by
  constructor
  · obtain ⟨b, hj⟩ := break_card_of_antitone w aw (fun y => w x < y) fun _ _ l h => h.trans_le l
    set j := #{c | w x < w c}
    have jx : j ≤ x.val := not_lt.1 fun h => lt_irrefl _ ((hj x).1 h)
    have h := (H j b).2
    have sp : ∑ c, w c = sj j w + ∑ c ∈ univ.filter (fun c : Fin n => ¬ c.val < j), w c := by
      rw [sj, sum_filter_add_sum_filter_not]
    have cr : #(univ.filter fun c : Fin n => ¬ c.val < j) = n - j := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun c : Fin n => c.val < j)
      rw [card_lt b.1, card_univ, Fintype.card_fin] at this; omega
    have le : ∑ c ∈ univ.filter (fun c : Fin n => ¬ c.val < j), w c ≤ ((n - j : ℕ) : ℝ) * w x := by
      rw [← cr, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun c hc => ?_
      exact not_lt.1 fun l => (mem_filter.1 hc).2 ((hj c).2 l)
    have nj : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - j by omega)
    rw [Nat.cast_sub b.1] at le nj
    nlinarith
  · obtain ⟨b, hj⟩ := break_card_of_antitone w aw (fun y => w x ≤ y) fun _ _ l h => h.trans l
    set j := #{c | w x ≤ w c}
    have jx : x.val < j := (hj x).2 le_rfl
    have h := (H j b).1
    have ge : (j : ℝ) * w x ≤ sj j w := by
      have := sum_le_sum (s := univ.filter fun c : Fin n => c.val < j) (f := fun _ => w x) (g := w)
        fun c hc => (hj c).1 (mem_filter.1 hc).2
      rwa [sum_const, card_lt b.1, nsmul_eq_mul] at this
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    nlinarith
end InducedModule.LanglandsExponentBounds
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L in
theorem InducedModule.langlandsExponentBounds_holds : InducedModule.LanglandsExponentBounds := by
  intro n β β' a ε a' ε' hd hd' an lk hs lo hi hb
  obtain ⟨S', A⟩ := LocalHarmonicAnalysis.Lr.admissible_real LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n β' a' ε' hd' an
  obtain ⟨S, U⟩ := InducedModule.LanglandsExponentBounds.uaR LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv β a ε hd
  obtain ⟨f₀, h0, f₀', h0', n0', l⟩ := lk
  have hν : ∀ x, lo ≤ (a (β.blk x)).2 ∧ (a (β.blk x)).2 ≤ hi := fun x => hb _
  have H : ∀ j, Brk (fun x => (a' (β'.blk x)).2) j → sj j (fun x => (a' (β'.blk x)).2) ≤ j * hi ∧
      sj j (fun x => (a' (β'.blk x)).2) ≤ (∑ x, (a (β.blk x)).2) - (n - j) * lo := fun j b =>
    ⟨InducedModule.LanglandsExponentBounds.sj_le_of_exponentLowerBound LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.mon LocalHarmonicAnalysis.Lr.gk LocalHarmonicAnalysis.Lr.psi LocalHarmonicAnalysis.Lr.inv LocalHarmonicAnalysis.Lr.big A U h0' h0 n0' l b
      fun ℓ L _ hL hs => (InducedModule.LanglandsExponentBounds.lin _ ℓ L lo hi hL hs hν).1,
     InducedModule.LanglandsExponentBounds.sj_le_of_exponentLowerBound LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.mon LocalHarmonicAnalysis.Lr.gk LocalHarmonicAnalysis.Lr.psi LocalHarmonicAnalysis.Lr.inv LocalHarmonicAnalysis.Lr.big A U h0' h0 n0' l b
      fun ℓ L _ hL hs => (InducedModule.LanglandsExponentBounds.lin _ ℓ L lo hi hL hs hν).2⟩
  intro i
  obtain ⟨x, rfl⟩ := β'.surj i
  exact InducedModule.LanglandsExponentBounds.comb _ (an.comp_monotone β'.mono) _ lo hi H hs x
end
end
