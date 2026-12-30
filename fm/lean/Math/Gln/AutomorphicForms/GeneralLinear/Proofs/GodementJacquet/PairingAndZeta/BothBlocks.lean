import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.IteratedZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BlockZetaTerms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ConverseTheoremPreliminaries.St_base → St_ht → AllBlockMatrixIdentities → ZetaIntegralParabolicReduction → ZetaIntegralModerateGrowth → ConstantTermPairingProperties → FirstBlockZetaIntegral → St_dz2 → PoleClearingRankInduction := by
  intro _ hht hb hzp hzmg hdn1 hdz1 hdz2 k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hL hG i l r z c w y ω S' b L e Θ hCp hV hM hP hfin hyp Ψ hΨ
  have hLG : LG (emb ι : GL (Fin (i + l)) K →* G k (i + l)) Θ :=
    (hzmg k K μ Kp Ts ι π S hL hG (i + l) (i + l) r _ (hG.hm _)).1 Θ hM
  obtain ⟨N, cc, A, D, κ, σ₀, hADκ, hz⟩ := hzp K μ Kp Ts hL i l (G k (i + l)) (emb ι) Θ hLG hfin Ψ hΨ
  have ht := fun r' => term hht hb hzmg hdn1 hdz1 hdz2 k K μ Kp Ts ι π S hL hG i l r z c w y ω S' b L e
    (fun g => Θ (g * emb ι (κ r'))) hCp hV (hasModerateGrowthOfOrder_rightTranslate (hht k _) _ hM) (pairingCondition_rightTranslate hP _) hyp (A r') (hADκ r').1 (D r') (hADκ r').2.1
  choose N' E f σ hEf hs using ht
  let eq : (Σ r' : Fin N, Fin (N' r')) ≃ Fin (Fintype.card (Σ r' : Fin N, Fin (N' r'))) := Fintype.equivFin _
  refine ⟨Fintype.card (Σ r' : Fin N, Fin (N' r')), fun q s => cc (eq.symm q).1 * E _ (eq.symm q).2 s, fun q => f _ (eq.symm q).2,
    fun q => D (eq.symm q).1, fun q => κ (eq.symm q).1, |σ₀| + ∑ r', |σ r'|, ?_, ?_⟩
  · intro q
    exact ⟨((hEf _ _).1).const_mul _, (hEf _ _).2, (hADκ _).2.1, (hADκ _).2.2⟩
  intro s hs' d
  have hσ0 : σ₀ < s.re := by
    have := Finset.sum_nonneg (fun r' (_ : r' ∈ Finset.univ) => abs_nonneg (σ r'))
    linarith [le_abs_self σ₀]
  have hσ : ∀ r', σ r' < s.re := by
    intro r'
    have := Finset.single_le_sum (fun r' (_ : r' ∈ Finset.univ) => abs_nonneg (σ r')) (Finset.mem_univ r')
    linarith [le_abs_self (σ r'), abs_nonneg σ₀]
  have h1 : dn w y e (LocalGodementJacquetZeta μ (emb ι) Ψ Θ s) d = dn w y e (∑ r', cc r' • LocalGodementJacquetZeta μ ((emb ι).comp (bR hb i l)) (D r')
      (LocalGodementJacquetZeta μ ((emb ι).comp (bL hb i l)) (A r') (fun g => Θ (g * emb ι (κ r'))) (s - l / 2)) (s + i / 2)) d := by
    apply dn_congr; intro a
    rw [hz s hσ0 (bl a d) (apply_blockDiag_mul_embedding_unipotent_mul hb ι hP a d)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [localGodementJacquetZeta_iterated μ (emb ι) _ _ (embed_blockDiagonal_eq_mul hb ι i l)]
  rw [h1, blockPairing_sum_right _ _ _ (fun r' => ((hs r' s (hσ r') d).1)), Finset.mul_sum]
  rw [Equiv.sum_comp eq.symm (fun t : (Σ r' : Fin N, Fin (N' r')) => cc t.1 * E t.1 t.2 s *
    LocalGodementJacquetZeta μ (emb ι) (D t.1) (dn w y (f t.1 t.2) fun g => Θ (g * emb ι (κ t.1))) s d), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [mul_left_comm, (hs r' s (hσ r') d).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

end GeneralLinearForms.GodementJacquet.BlockZetaTerms
