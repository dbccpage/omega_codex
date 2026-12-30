import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.SpectralTheory.EigenspaceProjection

open MeasureTheory Filter Complex
open scoped Classical ComplexConjugate BoundedContinuousFunction Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricOperatorParseval
open GeneralLinearForms.IwahoriForms

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_hs → SymmetricEigenvectorParseval := by
  intro hhs X _ _ _ _ μ _ V A C hcl hbd hsym φ ε hε
  obtain ⟨hfd, horth⟩ := hhs X μ V A C hcl hbd hsym
  have hsym' : ∀ φ ψ : V, ip μ (A φ).1 ψ.1 = ip μ φ.1 (A ψ).1 := hsym
  have hex : ∀ c : ℂ, ∃ p : V, A p = c • p ∧ (c ≠ 0 → ∀ e : V, A e = c • e → ip μ e.1 (φ.1 - p.1) = 0) ∧ (c = 0 → p = 0) := by
    intro c
    by_cases hc : c = 0
    · exact ⟨0, by simp, fun h => absurd hc h, fun _ => rfl⟩
    · obtain ⟨p, h1, h2⟩ := exists_eigenspace_projection μ V A C hbd c hc (hfd c hc) φ
      exact ⟨p, h1, fun _ => h2, fun h => absurd h hc⟩
  choose P hP1 hP2 hP0 using hex
  have orthP : ∀ c c', c ≠ c' → ip μ (P c).1 (P c').1 = 0 := by
    intro c c' hcc
    by_cases hc' : c' = 0
    · rw [hP0 c' hc']; exact boundedInner_zero_right μ _
    · exact inner_eigenvectors_eq_zero_of_symmetric μ V A C hbd hsym' c c' hc' hcc _ _ (hP1 c) (hP1 c')
  have ipSum : ∀ (t : Finset ℂ) c, c ∈ t → ip μ (P c).1 (∑ c' ∈ t, (P c').1) = ip μ (P c).1 (P c).1 := by
    intro t c hc
    rw [boundedInner_sum_right, Finset.sum_eq_single c (fun c' _ hne => orthP c c' (Ne.symm hne)) (fun h => absurd hc h)]
  have NqSum : ∀ t : Finset ℂ, SquareNormIntegral μ (∑ c ∈ t, (P c).1) = ∑ c ∈ t, SquareNormIntegral μ (P c).1 := by
    intro t
    have h1 : (SquareNormIntegral μ (∑ c ∈ t, (P c).1) : ℂ) = ((∑ c ∈ t, SquareNormIntegral μ (P c).1 : ℝ) : ℂ) := by
      rw [← boundedInner_self_eq_squareNormIntegral, boundedInner_sum_left, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun c hc => by rw [ipSum t c hc, boundedInner_self_eq_squareNormIntegral]
    exact_mod_cast h1
  have bessel : ∀ t : Finset ℂ, ∑ c ∈ t, SquareNormIntegral μ (P c).1 ≤ SquareNormIntegral μ φ.1 := by
    intro t
    set S := ∑ c ∈ t, (P c).1 with hS
    have h1 : ip μ S (φ.1 - S) = 0 := by
      rw [hS, boundedInner_sum_left]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [boundedInner_sub_right, ipSum t c hc, ← boundedInner_sub_right]
      by_cases h0 : c = 0
      · rw [hP0 c h0]; exact boundedInner_zero_left μ _
      · exact hP2 c h0 (P c) (hP1 c)
    have h2 : ip μ (φ.1 - S) S = 0 := by rw [boundedInner_conj_symm μ S (φ.1 - S), h1, map_zero]
    have h3 : (SquareNormIntegral μ φ.1 : ℂ) = ((SquareNormIntegral μ S + SquareNormIntegral μ (φ.1 - S) : ℝ) : ℂ) := by
      rw [← boundedInner_self_eq_squareNormIntegral]
      conv_lhs => rw [show φ.1 = S + (φ.1 - S) by abel]
      rw [boundedInner_add_left, boundedInner_add_right, boundedInner_add_right, h1, h2, boundedInner_self_eq_squareNormIntegral, boundedInner_self_eq_squareNormIntegral]
      push_cast; ring
    have h4 : SquareNormIntegral μ φ.1 = SquareNormIntegral μ S + SquareNormIntegral μ (φ.1 - S) := by exact_mod_cast h3
    rw [← NqSum t, h4]
    linarith [zero_le_Nq μ (φ.1 - S)]
  have hsa : Summable fun c => SquareNormIntegral μ (P c).1 := summable_of_sum_le (fun c => zero_le_Nq μ _) bessel
  set M := μ.real Set.univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set C' := |C| + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  have hCC : C ≤ C' := (le_abs_self C).trans (by linarith)
  have hbd' : ∀ ψ : V, ‖(A ψ).1‖ ≤ C' * ∫ x, ‖ψ.1 x‖ ∂μ := fun ψ =>
    (hbd ψ).trans (mul_le_mul_of_nonneg_right hCC (integral_nonneg fun x => norm_nonneg _))
  set g : ℂ → X →ᵇ ℂ := fun c => (A (P c)).1 with hg
  have gsum : ∀ t : Finset ℂ, ∑ c ∈ t, g c = (A (∑ c ∈ t, P c)).1 := by
    intro t; rw [map_sum]; simp [hg]
  have Psum : ∀ t : Finset ℂ, ((∑ c ∈ t, P c : V) : X →ᵇ ℂ) = ∑ c ∈ t, (P c).1 := by
    intro t; simp
  have hsg : Summable g := by
    rw [summable_iff_vanishing_norm]
    intro η hη
    set δ := η / (C' * (M + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsa (η * δ / C') (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun c _ => zero_le_Nq μ _)] at h1
    rw [gsum]
    have h2 := (hbd' (∑ c ∈ t, P c)).trans (mul_le_mul_of_nonneg_left (l1_le μ _ δ hδ0) hC'0.le)
    rw [Psum, NqSum] at h2
    refine lt_of_le_of_lt h2 ?_
    have h3 : C' * (δ * M) < η := by
      rw [hδ]
      have : C' * (η / (C' * (M + 1)) * M) = η * (M / (M + 1)) := by field_simp
      rw [this]
      have h4 : M / (M + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith
    have h5 : C' * ((∑ c ∈ t, SquareNormIntegral μ (P c).1) / δ) < η := by
      have h6 : (∑ c ∈ t, SquareNormIntegral μ (P c).1) / δ < η / C' := by
        rw [div_lt_iff₀ hδ0]
        calc ∑ c ∈ t, SquareNormIntegral μ (P c).1 < η * δ / C' := h1
          _ = η / C' * δ := by ring
      calc C' * ((∑ c ∈ t, SquareNormIntegral μ (P c).1) / δ) < C' * (η / C') := mul_lt_mul_of_pos_left h6 hC'0
        _ = η := by field_simp
    calc C' * ((δ * M + (∑ c ∈ t, SquareNormIntegral μ (P c).1) / δ) / 2) = (C' * (δ * M) + C' * ((∑ c ∈ t, SquareNormIntegral μ (P c).1) / δ)) / 2 := by ring
      _ < η := by linarith
  have hHas := hsg.hasSum
  set χ := ∑' c, g c with hχ
  have hχV : χ ∈ V := hcl.mem_of_tendsto hHas (Eventually.of_forall fun t => V.sum_mem fun c _ => (A (P c)).2)
  have hperp : ∀ c : ℂ, c ≠ 0 → ∀ e ∈ Module.End.eigenspace A c, ∫ x, (A φ - ⟨χ, hχV⟩ : V).1 x * conj (e.1 x) ∂μ = 0 := by
    intro c hc e he
    have he' := Module.End.mem_eigenspace_iff.mp he
    show ip μ ((A φ).1 - χ) e.1 = 0
    by_cases he0 : e = 0
    · rw [he0]; exact boundedInner_zero_right μ _
    have hcr := conj_eigenvalue_eq_of_symmetric μ V A C hbd hsym' c hc e he' he0
    set Le : (X →ᵇ ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous { toFun := fun f => ip μ f e.1, map_add' := fun f₁ f₂ => boundedInner_add_left μ _ _ _, map_smul' := fun a f => boundedInner_smul_left μ a _ _ } (‖e.1‖ * M)
      (fun f => by rw [mul_comm]; exact norm_boundedInner_le μ f e.1) with hLe
    have h1 : HasSum (fun c' => Le (g c')) (Le χ) := Le.hasSum hHas
    have h2 : ∀ c', c' ≠ c → Le (g c') = 0 := by
      intro c' hne
      show ip μ (A (P c')).1 e.1 = 0
      rw [hP1 c']
      show ip μ (c' • (P c').1) e.1 = 0
      rw [boundedInner_smul_left, inner_eigenvectors_eq_zero_of_symmetric μ V A C hbd hsym' c' c hc hne _ _ (hP1 c') he', mul_zero]
    have h3 : Le χ = Le (g c) := h1.unique (hasSum_single c h2)
    have h4 : ip μ χ e.1 = c * ip μ (P c).1 e.1 := by
      have : Le χ = ip μ χ e.1 := rfl
      rw [← this, h3]
      show ip μ (A (P c)).1 e.1 = _
      rw [hP1 c]
      exact boundedInner_smul_left μ c _ _
    have h5 : ip μ (A φ).1 e.1 = c * ip μ φ.1 e.1 := by
      rw [hsym' φ e, he']
      show ip μ φ.1 (c • e.1) = _
      rw [boundedInner_smul_right, hcr]
    rw [boundedInner_sub_left, h4, h5, ← mul_sub, ← boundedInner_sub_left, boundedInner_conj_symm μ e.1 (φ.1 - (P c).1), hP2 c hc e he', map_zero, mul_zero]
  have hkill := horth (A φ - ⟨χ, hχV⟩) hperp
  have hA3 : A (A (A φ)) = A (A ⟨χ, hχV⟩) := by
    rw [map_sub, map_sub, sub_eq_zero] at hkill; exact hkill
  have hK : ∀ ψ : V, ‖(A ψ).1‖ ≤ C' * M * ‖ψ.1‖ := fun ψ => by
    calc ‖(A ψ).1‖ ≤ C' * ∫ x, ‖ψ.1 x‖ ∂μ := hbd' ψ
      _ ≤ C' * (‖ψ.1‖ * M) := mul_le_mul_of_nonneg_left (l1_sup μ ψ.1) hC'0.le
      _ = C' * M * ‖ψ.1‖ := by ring
  set K := C' * M with hKd
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hHas) (ε / (K * K + 1)) (by positivity)
  have hF' := hF F le_rfl
  rw [dist_eq_norm] at hF'
  refine ⟨F.erase 0, fun c => A (A (A (P c))), fun c hc => ⟨Finset.ne_of_mem_erase hc, ?_⟩, ?_⟩
  · show A (A (A (P c))) ∈ _
    rw [Module.End.mem_eigenspace_iff]; simp only [map_smul, hP1 c]
  · have h0 : ∑ c ∈ F.erase 0, (A (A (A (P c)))).1 = ∑ c ∈ F, (A (A (A (P c)))).1 := by
      refine Finset.sum_erase _ ?_
      rw [hP0 0 rfl]; simp
    rw [h0, hA3]
    have h1 : (A (A ⟨χ, hχV⟩)).1 - ∑ c ∈ F, (A (A (A (P c)))).1 = (A (A (⟨χ, hχV⟩ - ∑ c ∈ F, A (P c)))).1 := by
      rw [map_sub, map_sub, map_sum, map_sum]; simp
    rw [h1]
    have h2 : ((⟨χ, hχV⟩ - ∑ c ∈ F, A (P c) : V) : X →ᵇ ℂ) = -(∑ c ∈ F, g c - χ) := by simp [hg]
    have h3 := (hK (A (⟨χ, hχV⟩ - ∑ c ∈ F, A (P c)))).trans (mul_le_mul_of_nonneg_left (hK _) hK0)
    rw [h2, norm_neg] at h3
    refine lt_of_le_of_lt h3 ?_
    calc K * (K * ‖∑ c ∈ F, g c - χ‖) = K * K * ‖∑ c ∈ F, g c - χ‖ := by ring
      _ ≤ K * K * (ε / (K * K + 1)) := mul_le_mul_of_nonneg_left hF'.le (by positivity)
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end GeneralLinearForms.Proofs₂.SymmetricOperatorParseval
