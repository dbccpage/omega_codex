import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Recurrence.RightTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.TorusLaurentExpansion

theorem main : FiniteTemperedness.St_alg → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → ConverseTheoremPreliminaries.LocalCartanDecomposition → IwahoriForms.St_g1 → GodementJacquet.AdicCompletionProperMeasure → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.SimpleVectorExists → WhittakerRays.LevelVectorsFiniteDimensional → WhittakerRays.LevelAnnihilatorDependsOnClass → FiniteTemperedness.St_rec := by
  intro ha hb hc hp hm hcar hg hF h1 hco hL hlev hcl hsm a1 a2 k _ _ _ v n ϖ t hl
  have C := hc k n
  obtain ⟨d, P, hP⟩ := exists_monic_recurrence_partialScalar ha hb C hm hcar hg hF hl
  obtain ⟨e, he, hd⟩ := hP _ (LocalRightTranslation₂ v n)
  obtain ⟨M, -, hM, -⟩ := NewformConstruction.idele_full (hb k) v (Units.mk0 t hl.2.1)
  have lv : ∀ F : G k n → ℂ, Lev {v} M F ↔ F ∈ FixedVectorSubmodule (KlS (hb k) C v t) (LocalRightTranslation₂ v n) := fun F => by rw [hlev, hM, mem_fixed_iff_level]; rfl
  refine ⟨d, fun h φ₀ hφ₀ i _ hi => ?_⟩
  obtain ⟨p, p1, p2, p3⟩ : ∃ p : ℂ[X], p.Monic ∧ p.natDegree = d ∧ ∀ ψ, InCuspidalClass ⟨n, h, φ₀, hφ₀⟩ ψ → Lev {v} M ψ →
      ∀ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) → (∀ F : G k n → ℂ, act μ F = ∑ j ∈ Finset.range (d + 1), p.coeff j • P.mean (blockScalarDiagonal i ϖ ^ j) fun x => LocalRightTranslation₂ v n x F) → act μ ψ = 0 := by
    by_cases hx : ∃ φ, InCuspidalClass ⟨n, h, φ₀, hφ₀⟩ φ ∧ Lev {v} M φ
    · obtain ⟨φ, c1, c2⟩ := hx
      obtain ⟨φ', e1, e2, e3⟩ := hsm k v _ φ M c1 c2
      have c' := hcl k _ φ φ' {v} c1 e1.1 e2
      have E : Submodule.span ℂ {ψ | ψ ∈ spn {v} φ' ∧ Lev (↑({v} : Finset (Pl k))) M ψ} = Sp (LocalRightTranslation₂ v n) φ' ⊓ FixedVectorSubmodule (KlS (hb k) C v t) (LocalRightTranslation₂ v n) := by
        rw [← Submodule.span_eq (_ ⊓ _)]; congr 1; ext ψ
        rw [Finset.coe_singleton, sp_eq C]; exact and_congr_right fun _ => lv ψ
      obtain ⟨p, p1, p2, p3⟩ := hd φ' (E ▸ a1 k _ φ' {v} M c') (fun ψ hψ h0 => by
        rw [sp_eq C] at hψ ⊢; exact e3.2 ψ ⟨hψ.1, (lv ψ).2 hψ.2⟩ h0) i hi
      refine ⟨p, p1, p2, fun ψ c hψ μ m1 m2 => ?_⟩
      have m3 : ∀ F, Lev {v} M F → act μ F = ∑ j ∈ Finset.range (d + 1), p.coeff j • e (LocalRightTranslation₂ v n (blockScalarDiagonal i ϖ ^ j) F) := fun F hF => by
        rw [m2]; exact Finset.sum_congr rfl fun j _ => by rw [he.eq _ _ ((lv F).1 hF)]
      refine a2 k v _ φ' ψ M μ c' c m1 (fun F hF => ?_) (fun F f1 f2 => ?_) hψ
      · rw [m3 F hF, lv]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he.fx _ _ ((lv F).1 hF))
      · rw [m3 F f2]; exact p3 F ⟨by rwa [sp_eq C], (lv F).1 f2⟩
    · exact ⟨X ^ d, monic_X_pow d, natDegree_X_pow d, fun ψ c l => absurd ⟨ψ, c, l⟩ hx⟩
  refine ⟨p, p1, p2, fun c hc' w hw κ hκ l hl' => ?_⟩
  induction hw using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h, h', add_zero]
  | smul a _ _ h => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, h, mul_zero]
  | mem w hw =>
    obtain ⟨φ, y, c1, c2, hy, rfl⟩ := hw
    have s1 : LocalRightTranslation₂ v n κ φ ∈ spn {v} φ := by rw [← sp_eq C]; exact Submodule.subset_span ⟨κ, rfl⟩
    have c3 : InCuspidalClass ⟨n, h, φ₀, hφ₀⟩ (LocalRightTranslation₂ v n κ φ) := hcl k _ φ _ {v} c1 s1 fun h0 => c1.1.ne (funext fun g => by
      have := congrFun h0 (g * (finitePlaceEmbedding v κ)⁻¹)
      rwa [localRightTranslation_apply, inv_mul_cancel_right] at this)
    have c4 : HasLevelAlong v (finitePlaceEmbedding v) t (LocalRightTranslation₂ v n κ φ) := fun z hz g => by
      rw [localRightTranslation_apply, localRightTranslation_apply, ← c2 _ (kl_normal (hb k) C hκ hz) (g * finitePlaceEmbedding v κ), map_mul, map_mul, map_inv]; congr 1; group
    obtain ⟨μ, m1, m2⟩ := mu C P (Finset.range (d + 1)) p.coeff fun j => blockScalarDiagonal i ϖ ^ j
    have z := p3 _ c3 ((lv _).2 ((mem_fixed_iff_level _ C _).2 c4)) μ m1 m2
    have z0 : co c 0 (0 : G k n → ℂ) = 0 := hL k n c 0 0 _ c3.1.cont
    have z1 := hL k n c 0 μ _ c3.1.cont
    rw [z, z0, m2] at z1
    have z2 := congrFun z1 (y * finitePlaceEmbedding v (dg fun a => ϖ ^ l a))
    rw [Finset.sum_apply] at z2
    refine (Finset.sum_congr rfl fun j _ => ?_).trans z2.symm
    have hϖ : ‖ϖ.val‖ ≤ 1 := by rw [nrm_unif hb v hl.1]; exact inv_le_one_of_one_le₀ (q_gt v).le
    have := P.mean_const (blockScalarDiagonal i ϖ ^ j) (fun x => AdaptedFunctions.lw v c (LocalRightTranslation₂ v n κ φ) y (dg (fun a => ϖ ^ l a) * x)) (AdaptedFunctions.lw v c (LocalRightTranslation₂ v n κ φ) y (dg (fun a => ϖ ^ l a) * blockScalarDiagonal i ϖ ^ j)) fun z hz => by
      rw [partialScalar_pow₂ hm]
      refine whittaker_congruenceSubgroup_mul_partialScalar (hb k) C hm hg hl.2.2 (χ := fun x => psi (algebraMap k (Ad k) c * ev v x)) (fun x y => by rw [LocalEmbeddingUnipotent.localToAdele_add, mul_add, (hp k).1]) (chi_one hb hp hc')
        (wh_lw_of_isCuspForm C hm hco c c3.1 hy) (localWhittaker_mul_congruenceSubgroup h1 c c4 y) i _ (fun a b e1 e2 => ?_) ?_ hz
      · simp only [Units.val_zpow_eq_zpow_val, norm_zpow]
        exact zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.2 ϖ.ne_zero) hϖ (hl' a b e1 e2)
      · rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hϖ
    rw [localWhittaker_mul_eq_rightTranslation h1, ← this]
    simp only [Pts.mean, AdaptedFunctions.lw, localRightTranslation_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul (finitePlaceEmbedding v) (dg _), mul_assoc]

end GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
