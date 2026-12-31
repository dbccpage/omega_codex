import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.TorusVariables
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.KoikeLittlewood
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.SplitMean
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

def mC {n : ℕ} (S : Finset ((Fin n ⊕ Fin n) × Fin n)) (θ : Fin n → ℝ) : ℂ := ∏ k ∈ S, UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) k.1

def cfC {n : ℕ} (x : Fin n → ℂ) (S : Finset ((Fin n ⊕ Fin n) × Fin n)) : ℂ := ∏ k ∈ S, -(x k.2)

def TorusIntegralSp (n : ℕ) (sp : Prop) (f : grp n sp → ℂ) (S : Finset ((Fin n ⊕ Fin n) × Fin n)) (μ : UnitaryLift.Dom n) : ℂ :=
  ∫ θ, (f (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) * mC S θ) *
    (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ) ∂nu n

def RootFactorSp {n : ℕ} (y x : Fin n → ℂ) : ℂ :=
  (∏ i, ∏ j, (1 - x i * x j)) / ((∏ i, ∏ j ∈ Ioi i, (1 - x i * x j)) * ∏ i, ∏ j, (1 - y i * x j))

def FSp (n : ℕ) (sp : Prop) (y x : Fin n → ℂ) (f : grp n sp → ℂ) : ℂ :=
  (((2 ^ n * n.factorial : ℕ)) : ℂ)⁻¹ * RootFactorSp y x *
    ∑' μ : UnitaryLift.Dom n, SymplecticTransfer.schur μ.1 y * ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC x S * TorusIntegralSp n sp f S μ

theorem prod_one_sub_symplecticEigenvalues_mul_eq_sum {n : ℕ} (x : Fin n → ℂ) (θ : Fin n → ℝ) :
    ∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * x i) =
      ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC x S * mC S θ := by
  have e1 : ∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * x i) =
      ∏ k : (Fin n ⊕ Fin n) × Fin n, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) k.1 * x k.2) :=
    (Fintype.prod_prod_type (fun k : (Fin n ⊕ Fin n) × Fin n => 1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) k.1 * x k.2)).symm
  rw [e1, prod_one_sub_expand]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold cfC mC
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ => by ring

theorem continuous_subsetMonomialSp {n : ℕ} (S : Finset ((Fin n ⊕ Fin n) × Fin n)) : Continuous (mC S) :=
  continuous_finsetProd _ fun k _ => (continuous_apply k.1).comp (cont_symplecticEigenvalues n)

theorem norm_subsetMonomialSp {n : ℕ} (S : Finset ((Fin n ⊕ Fin n) × Fin n)) (θ : Fin n → ℝ) : ‖mC S θ‖ = 1 := by
  unfold mC; rw [norm_prod]; simp [norm_symplecticEigenvalues]

theorem subsetMonomialSp_mem_symplecticTorusPolynomials {n : ℕ} (S : Finset ((Fin n ⊕ Fin n) × Fin n)) : mC S ∈ SymplecticTorusPolynomials n S.card := by
  have h := prod_mem_grad (SymplecticTorusPolynomials n) (one_mem_symplecticTorusPolynomials n) (fun L L' x y hx hy => mul_mem_symplecticTorusPolynomials hx hy) S
    (fun k => Sum.elim (fun i => symplecticTorusMonomial (Pi.single i (1 : ℤ))) (fun i => symplecticTorusMonomial (Pi.single i (-1 : ℤ))) k.1)
    (fun _ => 1) fun k _ => by
      rcases k with ⟨i | i, j⟩
      · exact Submodule.subset_span ⟨_, by rw [ArtinGaloisProofs.a12_l7n_triv7.l1_single]; simp, rfl⟩
      · exact Submodule.subset_span ⟨_, by rw [ArtinGaloisProofs.a12_l7n_triv7.l1_single]; simp, rfl⟩
  have e : mC S = ∏ k ∈ S, Sum.elim (fun i => symplecticTorusMonomial (Pi.single i (1 : ℤ))) (fun i => symplecticTorusMonomial (Pi.single i (-1 : ℤ))) k.1 := by
    funext θ
    simp only [mC, Finset.prod_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases k with ⟨i | i, j⟩
    · simp [symplecticEigenvalues_zU, symplecticTorusMonomial_single]
    · simp [symplecticEigenvalues_zU, symplecticTorusMonomial_single]
  rw [e]; simpa using h

theorem inert_torus_eq_littlewoodKernel_mul_rootFactorSp {n : ℕ} {sp : Prop} (hsp : ¬ sp) (ζ : ℂ) (Y X : PlaceSide sp → Fin n → ℂ)
    (hY : ∀ s i, ‖Y s i‖ < 1) (hX : ∀ s i, ‖X s i‖ < 1) (θ : Fin n → ℝ) :
    LocalFactorOnLocalGroup n sp ζ (fun s k => cR (fun s => entryMultiset₂ (Y s)) s k - cR (fun s => entryMultiset₂ (X s)) s k)
                            (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) =
      littlewoodKernel (Y sF) θ * (∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * X sF i)) * RootFactorSp (Y sF) (X sF) := by
  set y := Y sF; set x := X sF
  have cY : ∀ s, (entryMultiset₂ (Y s)).card ≤ n := fun s => (card_entryMultiset _).le
  have cX : ∀ s, (entryMultiset₂ (X s)).card ≤ n := fun s => (card_entryMultiset _).le
  have sY := summable_norm_cR (fun s => entryMultiset₂ (Y s)) cY fun s => norm_lt_one_of_mem_entryMultiset _ (hY s)
  have sX := summable_norm_cR (fun s => entryMultiset₂ (X s)) cX fun s => norm_lt_one_of_mem_entryMultiset _ (hX s)
  have hζ1 : ‖(1 : ℂ)‖ = 1 := by simp
  have hPLV : ∀ c : PlaceSide sp → ℕ+ → ℂ, LocalFactorOnLocalGroup n sp ζ c = LocalFactorOnLocalGroup n sp 1 c := fun c => by
    funext g; unfold LocalFactorOnLocalGroup LocalSideVariable; simp only [if_neg hsp]
  rw [hPLV, localFactorOnLocalGroup_sub 1 hζ1 _ _ sY sX, ← hPLV, ← hPLV]
  have pw : ∀ (v : Fin n → ℂ) (k : ℕ), 1 ≤ k → ((entryMultiset₂ v).map (· ^ k)).sum = ∑ i, v i ^ k := fun v k _ => sum_map_pow_entryMultiset v k
  rw [symplectic_torus_product_formula hsp ζ (fun s => entryMultiset₂ (Y s)) y (pw y) (hY sF) θ, symplectic_torus_product_formula hsp ζ (fun s => entryMultiset₂ (X s)) x (pw x) (hX sF) θ,
    exp_sub, exp_conjugatePlacePairing_inert hsp _ _ y x (pw y) (pw x) (fun i j => norm_mul_lt_one_of_lt_one (hY _ i) (hX _ j)),
    exp_conjugatePlacePairing_inert hsp _ _ x x (pw x) (pw x) (fun i j => norm_mul_lt_one_of_lt_one (hX _ i) (hX _ j))]
  have nz : ∀ (u v : Fin n → ℂ), (∀ i, ‖u i‖ < 1) → (∀ i, ‖v i‖ < 1) → ∏ i, ∏ j, (1 - u i * v j) ≠ 0 :=
    fun u v hu hv => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      one_sub_ne' (norm_mul_lt_one_of_lt_one (hu i) (hv j))
  have n1 := nz x x (hX _) (hX _)
  have n2 := nz y x (hY _) (hX _)
  have n3 : ∏ i, ∏ j ∈ Ioi i, (1 - x i * x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun j _ => one_sub_ne' (norm_mul_lt_one_of_lt_one (hX _ i) (hX _ j))
  have n4 : ∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne' (by rw [norm_mul, norm_symplecticEigenvalues, one_mul]; exact hX _ i)
  unfold littlewoodKernel RootFactorSp
  field_simp

theorem continuous_sum_coeff_mul_subsetMonomialSp {n : ℕ} (x : Fin n → ℂ) :
    Continuous fun θ : Fin n → ℝ => ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC x S * mC S θ :=
  continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_subsetMonomialSp S)

theorem norm_sum_coeff_mul_subsetMonomialSp_le {n : ℕ} (x : Fin n → ℂ) (θ : Fin n → ℝ) :
    ‖∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC x S * mC S θ‖ ≤ ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), ‖cfC x S‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [norm_mul, norm_subsetMonomialSp, mul_one]

theorem integral_mul_localExp_eq_meanSp {n : ℕ} {sp : Prop} (hsp : ¬ sp) (hSp : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) (μ : Measure (grp n sp))
    [hprob : IsProbabilityMeasure μ] (hinv : μ.IsMulLeftInvariant) (ζ : Circle) (Y X : PlaceSide sp → Fin n → ℂ)
    (hY : ∀ s i, ‖Y s i‖ < 1) (hX : ∀ s i, ‖X s i‖ < 1) (f : grp n sp → ℂ) (hf : f ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) :
    ∫ g, f g * LocalFactorOnLocalGroup n sp (ζ : ℂ) (fun s k => cR (fun s => entryMultiset₂ (Y s)) s k - cR (fun s => entryMultiset₂ (X s)) s k) g ∂μ =
      FSp n sp (Y sF) (X sF) f := by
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
  have hP : ∀ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∫ g, P g ∂μ = (((2 ^ n * n.factorial : ℕ)) : ℂ)⁻¹ *
      ∫ θ, P (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) *
        (((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ) ∂nu n := by
    intro P hPm
    rw [hSp n sp hsp μ hprob hinv P hPm, torusMean_eq]
  rw [weyl_ext μ _ _ (continuous_mk_diagonal_symplecticTorus hsp) _ (cont_wSp' n) _ bd_wSp' hP (fun g => f g * LocalFactorOnLocalGroup n sp (ζ : ℂ) c g)
    (hfc.mul hvc) hFa _ hFb]
  set φ : (Fin n → ℝ) → grp n sp := fun θ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ))) with hφ
  set Ψ : (Fin n → ℝ) → ℂ := fun θ => ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC (X sF) S * mC S θ with hΨ
  set D := RootFactorSp (Y sF) (X sF) with hD
  have e1 : ∀ θ, f (φ θ) * LocalFactorOnLocalGroup n sp (ζ : ℂ) c (φ θ) * wSp n θ =
      D * ((f (φ θ) * Ψ θ) * (littlewoodKernel (Y sF) θ * wSp n θ)) := by
    intro θ
    have hps := prod_one_sub_symplecticEigenvalues_mul_eq_sum (X sF) θ
    simp only [hφ, hΨ, hc]
    rw [inert_torus_eq_littlewoodKernel_mul_rootFactorSp hsp (ζ : ℂ) Y X hY hX θ, ← hps]; ring
  beta_reduce
  rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul]
  have hGc : Continuous fun θ => f (φ θ) * Ψ θ := (hfc.comp (continuous_mk_diagonal_symplecticTorus hsp)).mul (continuous_sum_coeff_mul_subsetMonomialSp _)
  have hGb : ∀ θ, ‖f (φ θ) * Ψ θ‖ ≤ Cf * ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), ‖cfC (X sF) S‖ := fun θ => by
    rw [norm_mul]
    exact mul_le_mul (hCf (φ θ)) (norm_sum_coeff_mul_subsetMonomialSp_le _ θ) (norm_nonneg _) ((norm_nonneg (f (φ θ))).trans (hCf (φ θ)))
  have hks := hasSum_littlewood_weighted n _ (hY sF) _ hGc _ hGb
  rw [← hks.tsum_eq]
  have e2 : ∀ ν : UnitaryLift.Dom n, ∫ θ, f (φ θ) * Ψ θ * (UnitaryLift.symplecticCharacter ν.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ) ∂nu n =
      ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC (X sF) S * TorusIntegralSp n sp f S ν := by
    intro ν
    have ee : ∀ θ, f (φ θ) * Ψ θ * (UnitaryLift.symplecticCharacter ν.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ) =
        ∑ S : Finset ((Fin n ⊕ Fin n) × Fin n), cfC (X sF) S * ((f (φ θ) * mC S θ) *
          (UnitaryLift.symplecticCharacter ν.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ)) := by
      intro θ
      simp only [hΨ, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => by ring
    have hint : ∀ S : Finset ((Fin n ⊕ Fin n) × Fin n), Integrable (fun θ => (f (φ θ) * mC S θ) *
        (UnitaryLift.symplecticCharacter ν.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ)) (nu n) := fun S =>
      integ_kSp ν _ ((hfc.comp (continuous_mk_diagonal_symplecticTorus hsp)).mul (continuous_subsetMonomialSp S)) Cf fun θ => by
        rw [norm_mul, norm_subsetMonomialSp, mul_one]; exact hCf _
    simp only [ee]
    rw [integral_finsetSum _ fun S _ => (hint S).const_mul _]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_const_mul]; rfl
  simp only [e2]
  unfold FSp
  rw [← hD]; ring

end ArtinGaloisProofs.a12_l7n_triv7
