import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.SplitSchurExpansion
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.CrossTerms
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

theorem one_sub_ne' {w : ℂ} (h : ‖w‖ < 1) : 1 - w ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e] at h; simp at h

theorem norm_mul_lt_one_of_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb.le) ha

theorem norm_lt_one_of_mem_entryMultiset {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) : ∀ β ∈ entryMultiset₂ y, ‖β‖ < 1 := fun β hβ => by
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_entryMultiset y β hβ; exact hy i

theorem split_torus_eq_prod_mul_rootFactorSU {n : ℕ} {sp : Prop} (hsp : sp) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (Y X : PlaceSide sp → Fin n → ℂ)
    (hY : ∀ s i, ‖Y s i‖ < 1) (hX : ∀ s i, ‖X s i‖ < 1) (θ : Fin (2 * n) → ℝ) :
    LocalFactorOnLocalGroup n sp ζ (fun s k => cR (fun s => entryMultiset₂ (Y s)) s k - cR (fun s => entryMultiset₂ (X s)) s k)
                            (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) =
      koikeKernelSU (fun i => ζ * Y sF i) (fun i => conj ζ * Y (sT' hsp) i) θ *
        ((∏ a, ∏ i, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a * (ζ * X sF i))) *
          (∏ a, ∏ i, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a)⁻¹ * (conj ζ * X (sT' hsp) i)))) *
        RootFactorSU ζ (Y sF) (Y (sT' hsp)) (X sF) (X (sT' hsp)) := by
  set y0 := Y sF; set y1 := Y (sT' hsp); set x0 := X sF; set x1 := X (sT' hsp)
  have cY : ∀ s, (entryMultiset₂ (Y s)).card ≤ n := fun s => (card_entryMultiset _).le
  have cX : ∀ s, (entryMultiset₂ (X s)).card ≤ n := fun s => (card_entryMultiset _).le
  have sY := summable_norm_cR (fun s => entryMultiset₂ (Y s)) cY fun s => norm_lt_one_of_mem_entryMultiset _ (hY s)
  have sX := summable_norm_cR (fun s => entryMultiset₂ (X s)) cX fun s => norm_lt_one_of_mem_entryMultiset _ (hX s)
  rw [localFactorOnLocalGroup_sub ζ hζ _ _ sY sX]
  have pw : ∀ (v : Fin n → ℂ) (k : ℕ), 1 ≤ k → ((entryMultiset₂ v).map (· ^ k)).sum = ∑ i, v i ^ k := fun v k _ => sum_map_pow_entryMultiset v k
  rw [unitary_torus_product_formula hsp ζ hζ (fun s => entryMultiset₂ (Y s)) y0 y1 (pw y0) (pw y1) (hY sF) (hY _) θ,
    unitary_torus_product_formula hsp ζ hζ (fun s => entryMultiset₂ (X s)) x0 x1 (pw x0) (pw x1) (hX sF) (hX _) θ,
    exp_sub, exp_conjugatePlacePairing_split hsp _ _ y0 y1 x0 x1 (pw y0) (pw y1) (pw x0) (pw x1)
      (fun i j => norm_mul_lt_one_of_lt_one (hY _ i) (hX _ j)) (fun i j => norm_mul_lt_one_of_lt_one (hY _ i) (hX _ j)),
    exp_conjugatePlacePairing_split hsp _ _ x0 x1 x0 x1 (pw x0) (pw x1) (pw x0) (pw x1)
      (fun i j => norm_mul_lt_one_of_lt_one (hX _ i) (hX _ j)) (fun i j => norm_mul_lt_one_of_lt_one (hX _ i) (hX _ j))]
  have hu : ∀ (c : ℂ) (v : Fin n → ℂ) i, ‖c‖ = 1 → ‖v i‖ < 1 → ‖c * v i‖ < 1 := fun c v i hc hv => by
    rw [norm_mul, hc, one_mul]; exact hv
  have hζ' : ‖conj ζ‖ = 1 := by rw [Complex.norm_conj, hζ]
  have nz : ∀ (u v : Fin n → ℂ), (∀ i, ‖u i‖ < 1) → (∀ i, ‖v i‖ < 1) → ∏ i, ∏ j, (1 - u i * v j) ≠ 0 :=
    fun u v hu hv => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      one_sub_ne' (norm_mul_lt_one_of_lt_one (hu i) (hv j))
  have nt : ∀ (c : ℂ) (v : Fin n → ℂ), ‖c‖ = 1 → (∀ i, ‖v i‖ < 1) →
      ∏ a, ∏ i, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a * (c * v i)) ≠ 0 := fun c v hc hv =>
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne' (by
      rw [norm_mul, norm_snocInvProd_torusExp θ a, one_mul]; exact hu c v i hc (hv i))
  have nt' : ∀ (c : ℂ) (v : Fin n → ℂ), ‖c‖ = 1 → (∀ i, ‖v i‖ < 1) →
      ∏ a, ∏ i, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a)⁻¹ * (c * v i)) ≠ 0 := fun c v hc hv =>
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne' (by
      rw [norm_mul, norm_inv, norm_snocInvProd_torusExp θ a, inv_one, one_mul]; exact hu c v i hc (hv i))
  have n1 := nz x0 x1 (hX _) (hX _)
  have n2 := nz x1 x0 (hX _) (hX _)
  have n3 := nz y0 x1 (hY _) (hX _)
  have n4 := nz y1 x0 (hY _) (hX _)
  have n5 := nz (fun i => ζ * x0 i) (fun i => conj ζ * x1 i) (fun i => hu _ _ i hζ (hX _ i))
    (fun i => hu _ _ i hζ' (hX _ i))
  have n6 := nt ζ x0 hζ (hX _)
  have n7 := nt' (conj ζ) x1 hζ' (hX _)
  unfold koikeKernelSU RootFactorSU
  field_simp
  have hA : ∏ x, ∏ x_1, (1 - ζ * y0 x * (starRingEnd ℂ) ζ * y1 x_1) =
      ∏ x, ∏ x_1, (1 - ζ * (starRingEnd ℂ) ζ * y0 x * y1 x_1) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rw [hA]; ring

theorem cont_Psi {n : ℕ} (ζ : ℂ) (x0 x1 : Fin n → ℂ) :
    Continuous fun θ : Fin (2 * n) → ℝ => ∑ S : Finset (Fin (2 * n + 1) × Fin n),
      ∑ S' : Finset (Fin (2 * n + 1) × Fin n), numeratorCoeffSU ζ x0 x1 S S' * (mS S θ * mS' S' θ) :=
  continuous_finsetSum _ fun S _ => continuous_finsetSum _ fun S' _ =>
    continuous_const.mul ((continuous_subsetMonomialSU S).mul (cont_mS' S'))

theorem bd_Psi {n : ℕ} (ζ : ℂ) (x0 x1 : Fin n → ℂ) (θ : Fin (2 * n) → ℝ) :
    ‖∑ S : Finset (Fin (2 * n + 1) × Fin n), ∑ S' : Finset (Fin (2 * n + 1) × Fin n),
      numeratorCoeffSU ζ x0 x1 S S' * (mS S θ * mS' S' θ)‖ ≤
      ∑ S : Finset (Fin (2 * n + 1) × Fin n), ∑ S' : Finset (Fin (2 * n + 1) × Fin n), ‖numeratorCoeffSU ζ x0 x1 S S'‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun S' _ => ?_))
  rw [norm_mul, norm_mul, norm_subsetMonomialSU, norm_mS', mul_one, mul_one]

theorem meanSU {n : ℕ} {sp : Prop} (hsp : sp) (hSU : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (μ : Measure (grp n sp))
    [hprob : IsProbabilityMeasure μ] (hinv : μ.IsMulLeftInvariant) (ζ : Circle) (Y X : PlaceSide sp → Fin n → ℂ)
    (hY : ∀ s i, ‖Y s i‖ < 1) (hX : ∀ s i, ‖X s i‖ < 1) (f : grp n sp → ℂ) (hf : f ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) :
    ∫ g, f g * LocalFactorOnLocalGroup n sp (ζ : ℂ) (fun s k => cR (fun s => entryMultiset₂ (Y s)) s k - cR (fun s => entryMultiset₂ (X s)) s k) g ∂μ =
      ContinuedMeanSU n sp ζ (Y sF) (Y (sT' hsp)) (X sF) (X (sT' hsp)) f := by
  have hζ : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  set c : PlaceSide sp → ℕ+ → ℂ := fun s k => cR (fun s => entryMultiset₂ (Y s)) s k - cR (fun s => entryMultiset₂ (X s)) s k with hc
  have sY := summable_norm_cR (fun s => entryMultiset₂ (Y s)) (fun s => (card_entryMultiset _).le) fun s => norm_lt_one_of_mem_entryMultiset _ (hY s)
  have sX := summable_norm_cR (fun s => entryMultiset₂ (X s)) (fun s => (card_entryMultiset _).le) fun s => norm_lt_one_of_mem_entryMultiset _ (hX s)
  have hsumm : Summable fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun sk => norm_sub_le _ _) (sY.add sX)
  obtain ⟨hfc, Cf, hCf⟩ := continuous_bounded_of_mem_tracePolynomials f hf
  obtain ⟨hA, Cv, hCv⟩ := localFactorOnLocalGroup_approx_and_bounded (n := n) (ζ : ℂ) hζ c hsumm
  have hvc := ArtinGaloisProofs.LocalTraceVariables.continuous_localFactorOnLocalGroup n sp (ζ : ℂ) hζ c hsumm
  set M := max Cf Cv with hM
  have hFa : Appr fun g => f g * LocalFactorOnLocalGroup n sp (ζ : ℂ) c g :=
    appr_mul (appr_of_mem_tracePolynomials hf) hA M (fun g => (hCf g).trans (le_max_left _ _)) fun g => (hCv g).trans (le_max_right _ _)
  have hFb : ∀ g, ‖f g * LocalFactorOnLocalGroup n sp (ζ : ℂ) c g‖ ≤ Cf * Cv := fun g => by
    rw [norm_mul]; exact mul_le_mul (hCf g) (hCv g) (norm_nonneg _) ((norm_nonneg _).trans (hCf g))
  have hP : ∀ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∫ g, P g ∂μ = ((2 * n + 1).factorial : ℂ)⁻¹ *
      ∫ θ, P (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) *
        (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ) ∂nu (2 * n) := by
    intro P hPm
    rw [hSU n sp hsp μ hprob hinv P hPm, torusMean_eq]
  rw [weyl_ext μ _ _ (continuous_mk_diagonal_snocInvProd hsp) _ (continuous_normSq_alternant_snocInvProd n) _ norm_normSq_alternant_snocInvProd_le hP (fun g => f g * LocalFactorOnLocalGroup n sp (ζ : ℂ) c g) (hfc.mul hvc) hFa _ hFb]
  set φ : (Fin (2 * n) → ℝ) → grp n sp := fun θ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))) with hφ
  set Ψ : (Fin (2 * n) → ℝ) → ℂ := fun θ => ∑ S : Finset (Fin (2 * n + 1) × Fin n),
      ∑ S' : Finset (Fin (2 * n + 1) × Fin n), numeratorCoeffSU (ζ : ℂ) (X sF) (X (sT' hsp)) S S' * (mS S θ * mS' S' θ)
    with hΨ
  set D := RootFactorSU (ζ : ℂ) (Y sF) (Y (sT' hsp)) (X sF) (X (sT' hsp)) with hD
  have e1 : ∀ θ, f (φ θ) * LocalFactorOnLocalGroup n sp (ζ : ℂ) c (φ θ) *
      (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ) =
      D * ((f (φ θ) * Ψ θ) * (koikeKernelSU (fun i => (ζ : ℂ) * Y sF i) (fun i => conj (ζ : ℂ) * Y (sT' hsp) i) θ *
        wSU n θ)) := by
    intro θ
    have hps := psi_expand (ζ : ℂ) (X sF) (X (sT' hsp)) θ
    simp only [hφ, hΨ, hc]
    rw [split_torus_eq_prod_mul_rootFactorSU hsp (ζ : ℂ) hζ Y X hY hX θ, ← hps, wSU]; ring
  beta_reduce
  rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul]
  have hGc : Continuous fun θ => f (φ θ) * Ψ θ := (hfc.comp (continuous_mk_diagonal_snocInvProd hsp)).mul (cont_Psi _ _ _)
  have hGb : ∀ θ, ‖f (φ θ) * Ψ θ‖ ≤ Cf * ∑ S : Finset (Fin (2 * n + 1) × Fin n),
      ∑ S' : Finset (Fin (2 * n + 1) × Fin n), ‖numeratorCoeffSU (ζ : ℂ) (X sF) (X (sT' hsp)) S S'‖ := fun θ => by
    rw [norm_mul]
    exact mul_le_mul (hCf (φ θ)) (bd_Psi _ _ _ θ) (norm_nonneg _) ((norm_nonneg (f (φ θ))).trans (hCf (φ θ)))
  have hy0 : ∀ i, ‖(ζ : ℂ) * Y sF i‖ < 1 := fun i => by rw [norm_mul, hζ, one_mul]; exact hY _ i
  have hy1 : ∀ i, ‖conj (ζ : ℂ) * Y (sT' hsp) i‖ < 1 := fun i => by
    rw [norm_mul, Complex.norm_conj, hζ, one_mul]; exact hY _ i
  have hks := hasSum_koike_weighted n _ _ hy0 hy1 _ hGc _ hGb
  rw [← hks.tsum_eq]
  have e2 : ∀ p : UnitaryLift.Dom n × UnitaryLift.Dom n, ∫ θ, f (φ θ) * Ψ θ *
      (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ) ∂nu (2 * n) =
      ∑ S : Finset (Fin (2 * n + 1) × Fin n), ∑ S' : Finset (Fin (2 * n + 1) × Fin n),
        numeratorCoeffSU (ζ : ℂ) (X sF) (X (sT' hsp)) S S' * TorusIntegralSU n sp f S S' p := by
    intro p
    have ee : ∀ θ, f (φ θ) * Ψ θ * (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ) =
        ∑ S : Finset (Fin (2 * n + 1) × Fin n), ∑ S' : Finset (Fin (2 * n + 1) × Fin n),
          numeratorCoeffSU (ζ : ℂ) (X sF) (X (sT' hsp)) S S' * ((f (φ θ) * (mS S θ * mS' S' θ)) *
            (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ)) := by
      intro θ
      simp only [hΨ, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => by ring
    have hint : ∀ (S S' : Finset (Fin (2 * n + 1) × Fin n)), Integrable (fun θ => (f (φ θ) * (mS S θ * mS' S' θ)) *
        (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ)) (nu (2 * n)) := fun S S' =>
      integrable_mul_schur_mul_weightSU p _ ((hfc.comp (continuous_mk_diagonal_snocInvProd hsp)).mul ((continuous_subsetMonomialSU S).mul (cont_mS' S'))) Cf fun θ => by
        rw [norm_mul, norm_mul, norm_subsetMonomialSU, norm_mS', mul_one, mul_one]; exact hCf _
    simp only [ee]
    rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun S' _ => (hint S S').const_mul _]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_finsetSum _ fun S' _ => (hint S S').const_mul _]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [integral_const_mul]; rfl
  simp only [e2]
  unfold ContinuedMeanSU
  rw [← hD]
  have hN : ((2 * n + 1).factorial : ℂ) = (((2 * n + 1).factorial : ℕ) : ℂ) := rfl
  rw [hN]; ring

end ArtinGaloisProofs.a12_l7n_triv7
