import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.IntegralBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

lemma typ (hlam : St_lam) (hnh : UnipotentCoordinatesHaarInvariant) (hlin : ArchimedeanRankinSelberg.St_lin) (hnq : UnipotentRadicalCoordinates) (hrs : St_rs2) (hp : ConcatenatedPartialIntegralSmooth) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) {n₁ n₂ : ℕ}
    (L₁ L₂ : List CharacterEntry) (l1 : L₁.length = n₁) (l2 : L₂.length = n₂) (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂))
    (hI : Integrable (fun v => BlockJacquetFunctional μ L₁ L₂ f (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v)) (muM μ n₂ n₁)) (y : GL (Fin (n₁ + n₂)) ℝ) (hy : Uni y) :
    ConcatenatedJacquetIntegral μ L₁ L₂ (fun x => f (x * y)) = ek (1 * SymmetricFunctions.sup 0 y) * ConcatenatedJacquetIntegral μ L₁ L₂ f := by
  have := hμ.1
  obtain ⟨e, -, he⟩ := hnq μ inferInstance hμ.1 n₁ n₂
  have hz : nN (cN y) = y := (hnh ℝ μ hμ.1 (n₁ + n₂)).2.1 y hy
  obtain ⟨e1, e2⟩ := he (cN y)
  rw [hz] at e1 e2
  set y₁ : GL (Fin n₁) ℝ := nN (e (cN y)).1.1 with hy1
  set y₂ : GL (Fin n₂) ℝ := nN (e (cN y)).1.2 with hy2
  set u := (e (cN y)).2 with hu
  have u1 : Uni y₁ := ((hnh ℝ μ hμ.1 n₁).1 _).1
  have u2 : Uni y₂ := ((hnh ℝ μ hμ.1 n₂).1 _).1
  have key : blockSwap₃ n₁ n₂ * y = bl y₁ y₂ * lo u * blockSwap₃ n₁ n₂ := by
    calc blockSwap₃ n₁ n₂ * y = (bl (wl n₁) (wl n₂))⁻¹ * (wl (n₁ + n₂) * y) := by rw [blockSwap₃, mul_assoc]
      _ = (bl (wl n₁) (wl n₂))⁻¹ * (bl (wl n₁) (wl n₂) * bl y₁ y₂ * lo u * blockSwap₃ n₁ n₂) := by rw [e1, blockDiag_mul_blockDiag₃]
      _ = _ := by group
  have pt : ∀ v : Fin n₂ → Fin n₁ → ℝ, BlockJacquetFunctional μ L₁ L₂ (fun x => f (x * y)) (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v) =
      ek (1 * SymmetricFunctions.sup 0 y) * (fun w => BlockJacquetFunctional μ L₁ L₂ f (lo w * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry w)) (tw y₁ y₂ v + u) := by
    intro v
    have a1 : lo v * blockSwap₃ n₁ n₂ * y = bl y₁ y₂ * (lo (tw y₁ y₂ v + u) * blockSwap₃ n₁ n₂) := by
      rw [mul_assoc, key, ← lo_add, ← mul_assoc, ← mul_assoc, lowerBlock_mul_blockDiag]; group
    have a2 : ek (-lowerLeftEntry v) = ek (lowerLeftEntry u) * ek (-lowerLeftEntry (tw y₁ y₂ v + u)) := by
      rw [← addChar_add_real, corner_add₂, corner_tw_of_unipotent y₁ y₂ u1 u2]; congr 1; ring
    have a3 : ek (1 * SymmetricFunctions.sup 0 y) = ek (1 * SymmetricFunctions.sup 0 y₁) * ek (1 * SymmetricFunctions.sup 0 y₂) * ek (lowerLeftEntry u) := by
      rw [e2, ← addChar_add_real, ← addChar_add_real]; congr 1; ring
    beta_reduce
    rw [LQ_comp_mul_right, a1, LQ_y μ hlam hrs hp hμ L₁ L₂ l1 l2 f hf y₁ y₂ u1 u2, a2, a3]
    ring
  have T := mpT hlin μ hμ.1 y₁ y₂ u1 u2 u
  unfold ConcatenatedJacquetIntegral
  simp only [pt]
  rw [integral_const_mul]
  congr 1
  have h := integral_map T.measurable.aemeasurable (f := fun w => BlockJacquetFunctional μ L₁ L₂ f (lo w * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry w)) (by rw [T.map_eq]; exact hI.aestronglyMeasurable)
  rw [T.map_eq] at h
  exact h.symm

theorem main : JacquetFunctionals.St_ext → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.St_k2 → ArchimedeanWhittaker.St_lam → ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → ArchimedeanRankinSelberg.St_lin → UnipotentRadicalCoordinates → St_rs2 → ConcatenatedPartialIntegralSmooth → ConcatenationTorusBound → RadicalIntegralConvergence → RadicalIntegralFunctional := by
  intro hext hk1d hk2 hlam hnh hlin hnq hrs hp hlqb hjcv μ hμ n₁ n₂ L₁ L₂ l1 l2 e₁ e₂ t1 t2 m1 m2 m3
  obtain ⟨K, C, hq⟩ := hlqb μ hμ n₁ n₂ L₁ L₂ l1 l2 e₁ e₂ t1 t2
  obtain ⟨C', hj⟩ := hjcv μ hμ n₁ n₂ e₁ e₂ m1 m2 m3
  have pos : ∀ t : Fin (n₁ + n₂) → ℝˣ, 0 ≤ ∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₁ e₁ e₂ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val) := fun t =>
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by unfold md; positivity) _
  have B0 : ∀ (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) B, PBk K f B → 0 ≤ B := fun f B h =>
    (norm_nonneg _).trans (h [] (by simp) 1 (by simp [IsUnitaryGL]))
  have jb : ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∀ B, PBk K f B → ∀ δ : ℝ, 0 < δ →
      Integrable (fun v => BlockJacquetFunctional μ L₁ L₂ f (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v)) (muM μ n₂ n₁) ∧ ‖ConcatenatedJacquetIntegral μ L₁ L₂ f‖ ≤ (|C| * B + δ) * max C' 0 := by
    intro f hf B hB δ hδ
    have b0 := B0 f B hB
    refine jacquet_integral_integrable_and_norm_le μ e₁ e₂ C' hj _ (hq f hf B hB).1 _ (by positivity) fun y t o hy ho => ?_
    refine ((hq f hf B hB).2 y t o hy ho).trans (mul_le_mul_of_nonneg_right ?_ (pos t))
    nlinarith [le_abs_self C]
  have hI : ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), Integrable (fun v => BlockJacquetFunctional μ L₁ L₂ f (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v)) (muM μ n₂ n₁) := fun f hf => by
    obtain ⟨B, hB⟩ := exists_pbk_of_mem_II hk1d hk2 _ _ f hf K
    exact (jb f hf B hB 1 one_pos).1
  refine ⟨hI, ?_⟩
  obtain ⟨J, hJ⟩ := hext _ (NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)) (ConcatenatedJacquetIntegral μ L₁ L₂) fun f hf f' hf' a => by
    refine ⟨(hk1d ℝ _ _ f f' hf hf').1 a, ?_⟩
    unfold ConcatenatedJacquetIntegral
    rw [← integral_const_mul, ← integral_add ((hI f hf).const_mul a) (hI f' hf')]
    congr 1; funext v
    rw [LQ_smul_add]; ring
  refine ⟨J, hJ, ⟨K, |C| * max C' 0, fun f hf B hB => ?_⟩, fun f hf y hy => ?_⟩
  · rw [hJ f hf]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := (jb f hf B hB (ε / (max C' 0 + 1)) (by positivity)).2
    have m0 : 0 ≤ max C' 0 := le_max_right _ _
    have : ε / (max C' 0 + 1) * max C' 0 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    calc _ ≤ _ := h
      _ = |C| * max C' 0 * B + ε / (max C' 0 + 1) * max C' 0 := by ring
      _ ≤ _ := by linarith
  · rw [hJ f hf, hJ _ ((hk1d ℝ _ _ f f hf hf).2.2.2.2 y)]
    exact typ hlam hnh hlin hnq hrs hp μ hμ L₁ L₂ l1 l2 f hf (hI f hf) y hy

end GeneralLinearForms.Proofs₂.JacquetIntegralFunctional
