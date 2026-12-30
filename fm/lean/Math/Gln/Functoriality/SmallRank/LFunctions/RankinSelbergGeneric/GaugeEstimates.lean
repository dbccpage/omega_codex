import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.HeightIntegrability
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.Statements
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.DualIntegral
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeightIntegrability
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory RankinSelbergTheory.ArchimedeanIwasawa RankinSelbergTheory.UnfoldingMajorant
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct ideleToAdele jG adelicMatrixHom₂)
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
theorem exists_dA_eq_of_diagonal {b : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ b) (h' : IsDiagonalElement₃ b⁻¹) : ∃ τ : Fin n → IdeleGroup₃ K, dA τ = ((b, 1) : G K n) ∧
    ∀ i, (ideleToAdele (τ i)).1 = ent b i i ∧ (ideleToAdele (τ i)⁻¹).1 = ent b⁻¹ i i := by
  have e1 : ∀ i, ((ent b i i, 1) : AdeleRingProduct K) * (ent b⁻¹ i i, 1) = 1 := fun i => Prod.ext (ent_mul_ent_inv_of_diagonal h i) (by simp)
  choose τ hτ using fun i => LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit (IsUnit.of_mul_eq_one _ (e1 i))
  refine ⟨τ, ?_, fun i => ?_⟩
  · refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext ?_)
    rw [toAdelicGL_diagonal]
    have key : ∀ i j, (jG ((b, 1) : G K n)).val i j = (ent b i j, (1 : GF K n).val i j) := fun i j => Prod.ext (adelicMatrix_entry_fst _ _ _) rfl
    refine Matrix.ext fun i j => ?_
    rw [key]
    show (Matrix.diagonal fun i => ideleToAdele (τ i)) i j = _
    by_cases e : i = j
    · subst e; rw [Matrix.diagonal_apply_eq, hτ i]; simp
    · rw [Matrix.diagonal_apply_ne _ e, h i j e]; simp [Matrix.one_apply_ne e]; rfl
  · have e2 : ideleToAdele (τ i)⁻¹ = (ent b⁻¹ i i, 1) := by
      have a1 : ideleToAdele (τ i)⁻¹ * ideleToAdele (τ i) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc ideleToAdele (τ i)⁻¹ = ideleToAdele (τ i)⁻¹ * (ideleToAdele (τ i) * (ent b⁻¹ i i, 1)) := by rw [hτ i, e1, mul_one]
        _ = _ := by rw [← mul_assoc, a1, one_mul]
    rw [hτ i, e2]; exact ⟨rfl, rfl⟩
theorem root_all {C : Set (ArchimedeanGL₃ K n)} (hC : IsCompact C) (bb : Bool) : ∃ κ ≥ (0 : ℝ), ∀ φ : G K n → ℂ, IsSmoothBoundedCuspidal φ →
    ∀ (j : ℕ) (B : ℝ), 0 ≤ B → RightDerivativesBounded₂ j B φ → ∀ (b : ArchimedeanGL₃ K n), IsDiagonalElement₃ b → IsDiagonalElement₃ b⁻¹ → ∀ c ∈ C, ∀ (i : ℕ) (l : i + 1 < n),
      ‖PartialWhittakerCoefficient (χb K bb) 1 φ (b * c, 1)‖ * ‖ent b ⟨i, by omega⟩ ⟨i, by omega⟩ * ent b⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩‖ ^ j ≤ B * κ ^ j := by
  have ex : ∀ i : Fin n, ∃ κ ≥ (0 : ℝ), ∀ (l : i.val + 1 < n), ∀ φ : G K n → ℂ, IsSmoothBoundedCuspidal φ →
      ∀ (j : ℕ) (B : ℝ), RightDerivativesBounded₂ j B φ → ∀ (τ : Fin n → IdeleGroup₃ K) (c : G K n), c.1 ∈ C →
      ‖PartialWhittakerCoefficient (χb K bb) 1 φ (dA τ * c)‖ * ‖(ideleToAdele (rt l τ)).1‖ ^ j ≤ B * κ ^ j := fun i => by
    by_cases l : i.val + 1 < n
    · obtain ⟨κ, k0, hk⟩ := root_W hC l bb
      exact ⟨κ, k0, fun _ => hk⟩
    · exact ⟨0, le_rfl, fun l' => absurd l' l⟩
  choose κ k0 hκ using ex
  refine ⟨∑ i, κ i, Finset.sum_nonneg fun i _ => k0 i, fun φ hφ j B B0 hS b hb hb' c hc i l => ?_⟩
  obtain ⟨τ, e, hτ⟩ := exists_dA_eq_of_diagonal hb hb'
  have := hκ ⟨i, by omega⟩ l φ hφ j B hS τ (c, 1) hc
  have e1 : dA τ * ((c, 1) : G K n) = (b * c, 1) := by rw [e]; exact Prod.ext rfl (one_mul _)
  have e2 : (ideleToAdele (rt l τ)).1 = ent b ⟨i, by omega⟩ ⟨i, by omega⟩ * ent b⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩ := by
    rw [rt, map_mul, Prod.fst_mul, (hτ _).1, (hτ _).2]
  rw [e1, e2] at this
  refine this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (k0 _) ?_ j) B0)
  exact Finset.single_le_sum (f := κ) (fun i _ => k0 i) (Finset.mem_univ (⟨i, by omega⟩ : Fin n))
theorem ent_archimedeanEmbedding (h : m ≤ n) (a : ArchimedeanGL₃ K m) (i j : Fin n) : ent (archimedeanEmbedding h a) i j =
    if q : i.val < m ∧ j.val < m then ent a ⟨i, q.1⟩ ⟨j, q.2⟩ else (1 : Matrix _ _ (ArchimedeanCompletionProduct K)) i j := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show ((archimedeanEmbedding h a).1 w).val i j = _
    rw [LocalIntegrandEulerProduct.archimedeanEmbedding_fst, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
    split_ifs with q
    · rfl
    · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
  · show ((archimedeanEmbedding h a).2 w).val i j = _
    rw [LocalIntegrandEulerProduct.archimedeanEmbedding_snd, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
    split_ifs with q
    · rfl
    · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
theorem Dg_emI_of_Dg (h : m ≤ n) {a : ArchimedeanGL₃ K m} (ha : IsDiagonalElement₃ a) : IsDiagonalElement₃ (archimedeanEmbedding h a) := fun i j e => by
  rw [ent_archimedeanEmbedding]
  split_ifs with q
  · exact ha _ _ (fun c => e (Fin.ext (Fin.mk.inj_iff.1 c)))
  · exact Matrix.one_apply_ne e
theorem ent_archimedeanEmbedding_diag_of_lt (h : m ≤ n) (a : ArchimedeanGL₃ K m) (i : ℕ) (l : i < m) (l' : i < n) : ent (archimedeanEmbedding h a) ⟨i, l'⟩ ⟨i, l'⟩ = ent a ⟨i, l⟩ ⟨i, l⟩ := by
  rw [ent_archimedeanEmbedding, dif_pos ⟨l, l⟩]
theorem ent_archimedeanEmbedding_diag_eq_one (h : m ≤ n) (a : ArchimedeanGL₃ K m) (l' : m < n) : ent (archimedeanEmbedding h a) ⟨m, l'⟩ ⟨m, l'⟩ = 1 := by
  rw [ent_archimedeanEmbedding, dif_neg (by simp), Matrix.one_apply_eq]
theorem nonneg_of_rightDerivativesBounded {φ : G K n → ℂ} {j B} (h : RightDerivativesBounded₂ j B φ) : 0 ≤ B :=
  (norm_nonneg (φ 1)).trans (EqualRankIntegral.norm_le_of_rightDerivativesBounded_zero (EqualRankIntegral.sem_of_le h (Nat.zero_le j)) 1)
theorem gauLt : RankinSelbergTheory.GenericDualIntegral.WhittakerGaugeLowerRank := by
  intro K _ _ n m h ν φ hm hν hφ
  have hn : 0 < n := by omega
  have mA : Measurable fun g : ArchimedeanGL₃ K m => PartialWhittakerCoefficient (χb K true) 1 φ (archimedeanEmbedding h.le g, 1) :=
    ((RankinSelbergTheory.WhittakerModels.continuous_WK (L2.ps_χb true) hφ.cont 1).comp
      (((_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ h.le).prodMk continuous_const))).measurable
  refine exists_gauge_of_simpleRoot_decay hm hν mA (fun u hu g => ?_) fun j => ?_
  · have e : ((archimedeanEmbedding h.le (u * g), 1) : G K n) = (archimedeanEmbedding h.le u, 1) * (archimedeanEmbedding h.le g, 1) := by
      rw [_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.archimedeanEmbedding_mul₂]; exact Prod.ext rfl (one_mul _).symm
    rw [e, LocalIntegrandEulerProduct.whittakerCoeff_archimedean_unipotent_mul true hφ (LocalIntegrandEulerProduct.archimedeanEmbedding_unipotent h.le hu), norm_mul, LocalIntegrandEulerProduct.norm_archimedeanCharacter, one_mul]
  · obtain ⟨κ, k0, hκ⟩ := root_all (K := K) (n := n) (((isCompact_archimedeanMaximalCompact (K := K) (n := m)).inv).image (_root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ h.le)) true
    obtain ⟨B, hB⟩ := hφ.bd j
    obtain ⟨B₀, hB₀⟩ := hφ.bd 0
    have B0 := nonneg_of_rightDerivativesBounded hB
    have B₀0 := nonneg_of_rightDerivativesBounded hB₀
    refine ⟨B₀ + B * κ ^ j, fun a ha ha' k hk s hs => ?_⟩
    have db := Dg_emI_of_Dg h.le ha
    have db' : IsDiagonalElement₃ (archimedeanEmbedding (K := K) h.le a)⁻¹ := by rw [← _root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.archimedeanEmbedding_inv]; exact Dg_emI_of_Dg h.le ha'
    have mk : archimedeanEmbedding (K := K) h.le k⁻¹ ∈ archimedeanEmbedding (K := K) h.le '' (ArchimedeanMaximalCompact₂ K m)⁻¹ := ⟨k⁻¹, Set.inv_mem_inv.2 (by simpa using hk), rfl⟩
    have R := hκ φ hφ j B B0 hB (archimedeanEmbedding h.le a) db db' _ mk
    have R₀ := hκ φ hφ 0 B₀ B₀0 hB₀ (archimedeanEmbedding h.le a) db db' _ mk 0 (by omega)
    simp only [pow_zero, mul_one] at R₀
    rw [← _root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.archimedeanEmbedding_mul₂] at R R₀
    have P : 0 ≤ B * κ ^ j := by positivity
    rcases hs with rfl | ⟨i, l, rfl⟩ | rfl
    · simp only [one_pow, mul_one]; linarith
    · have := R i (by omega)
      rw [ent_archimedeanEmbedding_diag_of_lt h.le a i (by omega), ← _root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.archimedeanEmbedding_inv, ent_archimedeanEmbedding_diag_of_lt h.le a⁻¹ (i + 1) l] at this
      linarith
    · have := R (m - 1) (by omega)
      have e1 : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, h⟩ := Fin.ext (by simp; omega)
      rw [ent_archimedeanEmbedding_diag_of_lt h.le a (m - 1) (by omega), ← _root_.ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.archimedeanEmbedding_inv, e1, ent_archimedeanEmbedding_diag_eq_one h.le a⁻¹ h, mul_one] at this
      linarith
end RankinSelbergTheory.HeightIntegrability
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeightIntegrability
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory RankinSelbergTheory.ArchimedeanIwasawa RankinSelbergTheory.UnfoldingMajorant RankinSelbergTheory.EqualRankIntegral
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct ideleToAdele jG adelicMatrixHom₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem inf_lr' (hn : 0 < n) (g : ArchimedeanGL₃ K n) (i) : inf (lr ((g, 1) : G K n)) i = ent g ⟨n - 1, by omega⟩ i := by
  have : lr ((g, 1) : G K n) i = (jG ((g, 1) : G K n)).val ⟨n - 1, by omega⟩ i := by
    rw [RankinSelbergTheory.MirabolicNormOneGroup.lastRow_eq_vecMul]
    simp only [vecMul, dotProduct]
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · simp [SymplecticTransfer.eA]; omega
    · intro b _ e
      have : b.val + 1 ≠ n := fun c => e (Fin.ext (by simp; omega))
      simp [SymplecticTransfer.eA, this]
    · simp
  show (lr _ i).1 = _
  rw [this]; exact adelicMatrix_entry_fst _ _ _
theorem last_le (hn : 0 < n) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (a : ArchimedeanGL₃ K n), ∀ k ∈ ArchimedeanMaximalCompact₂ K n,
    ‖ent a ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩‖ ≤ D * (1 + ‖inf (lr ((a * k⁻¹, 1) : G K n))‖) := by
  set L : Fin n := ⟨n - 1, by omega⟩ with hL
  obtain ⟨D₀, hD₀⟩ := (isCompact_archimedeanMaximalCompact (K := K) (n := n)).bddAbove_image (f := fun k => ∑ i, ‖ent k i L‖)
    (continuous_finsetSum _ fun i _ => (ent_cont i L).norm).continuousOn
  refine ⟨max D₀ 1, le_max_right _ _, fun a k hk => ?_⟩
  set X := inf (lr ((a * k⁻¹, 1) : G K n)) with hX
  have e : ent a L L = ∑ i, ent (a * k⁻¹) L i * ent k i L := by
    rw [← ent_mul, inv_mul_cancel_right]
  have b1 : ∀ i, ‖ent (a * k⁻¹) L i‖ ≤ ‖X‖ := fun i => by
    rw [← inf_lr' hn]; exact norm_le_pi_norm X i
  have X0 : 0 ≤ ‖X‖ := norm_nonneg _
  rw [e]
  calc ‖∑ i, ent (a * k⁻¹) L i * ent k i L‖ ≤ ∑ i, ‖X‖ * ‖ent k i L‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (b1 i) (norm_nonneg _)))
    _ = ‖X‖ * ∑ i, ‖ent k i L‖ := by rw [Finset.mul_sum]
    _ ≤ ‖X‖ * max D₀ 1 := mul_le_mul_of_nonneg_left ((hD₀ ⟨k, hk, rfl⟩).trans (le_max_left _ _)) X0
    _ ≤ max D₀ 1 * (1 + ‖X‖) := by
      have : 0 ≤ max D₀ 1 := zero_le_one.trans (le_max_right _ _)
      nlinarith
theorem int_T (r : ℕ) (h : Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) < r) {f : ArchimedeanRowVector K (Fin n) → ℂ} {T c : ℝ} (T0 : 0 ≤ T)
    (hf : ∀ y, ‖f y‖ * T ≤ c * (1 + ‖y‖) ^ (-(r : ℝ))) :
    ‖∫ y, f y ∂μI K (Fin n)‖ * T ≤ c * ∫ y : ArchimedeanRowVector K (Fin n), (1 + ‖y‖) ^ (-(r : ℝ)) ∂μI K (Fin n) := by
  have e : ‖∫ y, f y ∂μI K (Fin n)‖ * T = ‖∫ y, (T : ℂ) * f y ∂μI K (Fin n)‖ := by
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg T0, mul_comm]
  rw [e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((y_int r h).const_mul c) (.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg T0, mul_comm]
  exact hf y
theorem archimedean_WK_unipotent_inl_mul_of_PA (b) {Φ : G K n → ℂ} (hΦ : C2.IsMirabolicAutomorphic Φ) {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (g : G K n) :
    PartialWhittakerCoefficient (χb K b) 1 Φ ((u, 1) * g) = cb b u * PartialWhittakerCoefficient (χb K b) 1 Φ g := by
  obtain ⟨a, e⟩ := RankinSelbergTheory.WhittakerModels.character_archimedeanUnipotent b hu
  have := RankinSelbergTheory.C2.W_V (L2.ps_χb b) hΦ a g
  rw [e] at this
  rw [← this]
  congr 2
  exact (RankinSelbergTheory.pj_eq_self_of_ad_eq_one (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent hu)).symm
theorem gauEq : RankinSelbergTheory.GenericDualIntegral.WhittakerGaugeEqualRank := by
  intro K _ _ n ν U φy a z hn hν hU k
  have mA : Measurable fun g : ArchimedeanGL₃ K n => PartialWhittakerCoefficient (χb K true) 1 (AK' φy a) (g, 1) :=
    ((RankinSelbergTheory.WhittakerModels.continuous_WK (L2.ps_χb true) k.A_cont 1).comp (continuous_id.prodMk continuous_const)).measurable
  refine exists_gauge_of_simpleRoot_decay hn hν mA (fun u hu g => ?_) fun j => ?_
  · have e : ((u * g, 1) : G K n) = (u, 1) * (g, 1) := Prod.ext rfl (one_mul _).symm
    rw [e, archimedean_WK_unipotent_inl_mul_of_PA true (C2.mirabolicAutomorphic_of_continuous_of_invariant k.A_cont (k.A_P hn)) hu, norm_mul, LocalIntegrandEulerProduct.norm_archimedeanCharacter, one_mul]
  · set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 with hr
    have hrl : Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) < r := by omega
    set I : ℝ := ∫ y : ArchimedeanRowVector K (Fin n), (1 + ‖y‖) ^ (-(r : ℝ)) ∂μI K (Fin n) with hI
    have I0 : 0 ≤ I := integral_nonneg fun y => by have := rp y; positivity
    obtain ⟨κ, k0, hκ⟩ := root_all (K := K) (n := n) (isCompact_archimedeanMaximalCompact (K := K) (n := n)).inv true
    obtain ⟨α₀, N₀, hα₀⟩ := k.ab 0
    obtain ⟨αj, Nj, hαj⟩ := k.ab j
    obtain ⟨β₁, hβ₁⟩ := k.sem j (N₀ + r)
    obtain ⟨β₂, hβ₂⟩ := k.sem 0 (Nj + r)
    obtain ⟨D, D1, hD⟩ := last_le (K := K) hn
    have ps := L2.ps_χb (K := K) true
    have c2 : ∀ g : ArchimedeanGL₃ K n, ‖PartialWhittakerCoefficient (χb K true) 1 (AK' φy a) (g, 1)‖ * (1 + ‖inf (lr ((g, 1) : G K n))‖) ^ j ≤ β₂ * αj * I := fun g => by
      rw [RankinSelbergTheory.GenericDualIntegral.partialWhittakerCoefficient_kernel_eq_integral k hn]
      set x := inf (lr ((g, 1) : G K n)) with hx
      have x0 : 0 < 1 + ‖x‖ := rp x
      refine int_T r hrl (by positivity) fun y => ?_
      have e1 : ‖PartialWhittakerCoefficient (χb K true) 1 (φy y) (g, 1)‖ ≤ β₂ * (1 + ‖y‖) ^ (-((Nj + r : ℕ) : ℝ)) :=
        C2.norm_partialWhittakerCoefficient_le ps fun u => norm_le_of_rightDerivativesBounded_zero (hβ₂ y) _
      have e2 := hαj y x
      rw [Real.rpow_natCast] at e2
      have B0 := nonneg_of_rightDerivativesBounded (hβ₂ y)
      have ey : (1 + ‖y‖) ^ (-((Nj + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ (Nj : ℝ) = (1 + ‖y‖) ^ (-(r : ℝ)) := by
        rw [← Real.rpow_add (rp y)]; congr 1; push_cast; ring
      rw [norm_mul, mul_assoc]
      calc _ ≤ β₂ * (1 + ‖y‖) ^ (-((Nj + r : ℕ) : ℝ)) * (αj * (1 + ‖y‖) ^ (Nj : ℝ)) :=
            mul_le_mul e1 e2 (by positivity) B0
        _ = _ := by rw [← ey]; ring
    have c1 : ∀ a' : ArchimedeanGL₃ K n, IsDiagonalElement₃ a' → IsDiagonalElement₃ a'⁻¹ → ∀ kk ∈ ArchimedeanMaximalCompact₂ K n, ∀ (i : ℕ) (l : i + 1 < n),
        ‖PartialWhittakerCoefficient (χb K true) 1 (AK' φy a) (a' * kk⁻¹, 1)‖ *
          ‖ent a' ⟨i, by omega⟩ ⟨i, by omega⟩ * ent a'⁻¹ ⟨i + 1, l⟩ ⟨i + 1, l⟩‖ ^ j ≤ β₁ * κ ^ j * α₀ * I := fun a' ha ha' kk hk i l => by
      rw [RankinSelbergTheory.GenericDualIntegral.partialWhittakerCoefficient_kernel_eq_integral k hn]
      refine int_T r hrl (by positivity) fun y => ?_
      have B0 := nonneg_of_rightDerivativesBounded (hβ₁ y)
      have e1 := hκ (φy y) (k.sc y) j _ B0 (hβ₁ y) a' ha ha' kk⁻¹ (Set.inv_mem_inv.2 (by simpa using hk)) i l
      have e2 := hα₀ y (inf (lr ((a' * kk⁻¹, 1) : G K n)))
      simp only [CharP.cast_eq_zero, Real.rpow_zero, mul_one] at e2
      have ey : (1 + ‖y‖) ^ (-((N₀ + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ (N₀ : ℝ) = (1 + ‖y‖) ^ (-(r : ℝ)) := by
        rw [← Real.rpow_add (rp y)]; congr 1; push_cast; ring
      rw [norm_mul, mul_right_comm]
      calc _ ≤ β₁ * (1 + ‖y‖) ^ (-((N₀ + r : ℕ) : ℝ)) * κ ^ j * (α₀ * (1 + ‖y‖) ^ (N₀ : ℝ)) :=
            mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
        _ = _ := by rw [← ey]; ring
    have P1 : 0 ≤ β₂ * αj * I := (mul_nonneg (norm_nonneg _) (by positivity)).trans (c2 1)
    have d0 : 0 < D := one_pos.trans_le D1
    have Dj : 1 ≤ D ^ j := one_le_pow₀ D1
    refine ⟨max (D ^ j * (β₂ * αj * I)) (β₁ * κ ^ j * α₀ * I), fun a' ha ha' kk hk s hs => ?_⟩
    set W := ‖PartialWhittakerCoefficient (χb K true) 1 (AK' φy a) (a' * kk⁻¹, 1)‖ with hW
    have W0 : 0 ≤ W := norm_nonneg _
    have q := c2 (a' * kk⁻¹)
    set X := 1 + ‖inf (lr ((a' * kk⁻¹, 1) : G K n))‖ with hX
    have X1 : 1 ≤ X := by rw [hX]; linarith [norm_nonneg (inf (lr ((a' * kk⁻¹, 1) : G K n)))]
    rcases hs with rfl | ⟨i, l, rfl⟩ | rfl
    · refine le_max_of_le_left ?_
      rw [one_pow, mul_one]
      calc W ≤ W * X ^ j := le_mul_of_one_le_right W0 (one_le_pow₀ X1)
        _ ≤ β₂ * αj * I := q
        _ ≤ D ^ j * (β₂ * αj * I) := le_mul_of_one_le_left P1 Dj
    · exact le_max_of_le_right (c1 a' ha ha' kk hk i l)
    · refine le_max_of_le_left ?_
      calc _ ≤ W * (D * X) ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD a' kk hk) j) W0
        _ = D ^ j * (W * X ^ j) := by rw [mul_pow]; ring
        _ ≤ D ^ j * (β₂ * αj * I) := mul_le_mul_of_nonneg_left q (by positivity)
end RankinSelbergTheory.HeightIntegrability
end
end
