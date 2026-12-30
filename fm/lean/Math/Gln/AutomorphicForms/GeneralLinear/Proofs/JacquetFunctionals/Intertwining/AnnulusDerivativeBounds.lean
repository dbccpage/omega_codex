import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.FibreIntegralBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries GeneralLinearForms.Proofs₂.CellWordDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def cc (p q : Fin n) (c : 𝕜 × 𝕜 → ℂ) (b : Bool) : Option (Fin n × Fin n × Bool) → 𝕜 × 𝕜 → ℂ
  | none => fun v => fderiv ℝ c v (eb 𝕜 b, 0)
  | some r => fun v => c v * (maurerCartanCoefficient p q (eb 𝕜 b, 0) r v : ℂ)
def gg (f : GL (Fin n) 𝕜 → ℂ) : Option (Fin n × Fin n × Bool) → GL (Fin n) 𝕜 → ℂ
  | none => f
  | some r => fld r f

theorem annulusCutoff_derivedCoefficient (p q : Fin n) {c : 𝕜 × 𝕜 → ℂ} (hc : IsSmoothAnnulusCutoff c) (b : Bool) (o : Option (Fin n × Fin n × Bool)) : IsSmoothAnnulusCutoff (cc p q c b o) := by
  cases o with
  | none => exact hc.fd _
  | some r => exact hc.mul fun v hv => contDiffAt_xq_of_ss_ne_zero p q _ r v hv

theorem gg_mem_II (k1d : InducedSpaceStability) {M : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries M) (o : Option (Fin n × Fin n × Bool)) : gg f o ∈ NormalisedPrincipalSeries M := by
  cases o with
  | none => exact hf
  | some r => exact (k1d 𝕜 n M f f hf hf).2.1 _

theorem PBk_gg_of_PBk_succ {j : ℕ} {B : ℝ} {f : GL (Fin n) 𝕜 → ℂ} (hf : PBk (j + 1) f B) (o : Option (Fin n × Fin n × Bool)) : PBk j (gg f o) B := by
  cases o with
  | none => exact fun w hw x hx => hf w (by omega) x hx
  | some r =>
    intro w hw x hx
    have := hf (w ++ [r]) (by simp; omega) x hx
    simpa [wordDerivative, List.foldr_append, gg] using this

theorem dH (k1b : LieDerivativeRules) {p q : Fin n} (hpq : p ≠ q) {c : 𝕜 × 𝕜 → ℂ} (hc : IsSmoothAnnulusCutoff c) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (b : Bool) :
    (fun v => fderiv ℝ (fun v => c v * hv p q f v) v (eb 𝕜 b, 0)) = fun v => ∑ o, cc p q c b o v * hv p q (gg f o) v := by
  funext v
  rw [H_fd k1b hpq hc hf, Fintype.sum_option]
  rfl

theorem annulusCutoff_mul_of_smooth {p q : Fin n} (hpq : p ≠ q) {c : 𝕜 × 𝕜 → ℂ} (hc : IsSmoothAnnulusCutoff c) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : IsSmoothAnnulusCutoff (fun v => c v * hv p q f v) :=
  hc.mul fun v hv => contDiffAt_comp_completedBlock_of_smooth hpq hf v hv

theorem nonneg_of_derivBound₂ {j : ℕ} {B : ℝ} {f : GL (Fin n) 𝕜 → ℂ} (hf : PBk j f B) : 0 ≤ B :=
  le_trans (norm_nonneg _) (hf [] (by simp) 1 (by simp [IsUnitaryGL]))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem base (k3 : SmoothNormPolynomialGrowth) {p q : Fin n} (hpq : p ≠ q) (L : List CharacterEntry) (R : ℝ) (c : 𝕜 × 𝕜 → ℂ) (hc : IsSmoothAnnulusCutoff c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B, PBk 0 f B → ∀ t, ‖FibreIntegral₃ μ (fun v => c v * hv p q f v) t‖ ≤ C * B := by
  obtain ⟨A, r, h3⟩ := k3 𝕜 n L R 0
  obtain ⟨K, k0, hK⟩ := bbd c hc.1.continuous (fun v hv => (hc.2 v hv).2)
  have hK' : ∀ v, ‖c v‖ ≤ K := fun v => by
    refine le_trans (hK v.1 v.2) ?_
    have : bb v.2 ≤ 1 := by unfold bb; exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
    nlinarith
  refine ⟨|K * (A * 8 ^ r) * ∫ y, bb y ∂μ|, abs_nonneg _, fun M hM f hf B hB t => ?_⟩
  have b0 := nonneg_of_derivBound₂ hB
  have key : ∀ v : 𝕜 × 𝕜, 1 / 4 ≤ ss v → ss v ≤ 4 → ‖hv p q f v‖ ≤ A * 8 ^ r * B := fun v h1 h2 => by
    have := (h3 M hM f hf).2 B _ 8 (by norm_num) (Bn_eight_iv_of_ss_mem_annulus hpq v h1 h2) hB [] (by simp) 1 (by simp [IsUnitaryGL])
    simpa [wordDerivative, hv] using this
  have d0 : 0 ≤ A * 8 ^ r * B := le_trans (norm_nonneg _) (key (1, 0) (by simp [ss]; norm_num) (by simp [ss]))
  have h1 := Ps_le μ (H := fun v => c v * hv p q f v) (K * (A * 8 ^ r * B)) (fun v => by
    by_cases h : c v = 0
    · simp only [h, zero_mul, norm_zero]; positivity
    · rw [norm_mul]
      exact mul_le_mul (hK' v) (key v (hc.2 v h).1 (hc.2 v h).2) (norm_nonneg _) k0) (fun v hv => (hc.2 v (left_ne_zero_of_mul hv)).2) t
  refine le_trans h1 ?_
  calc K * (A * 8 ^ r * B) * ∫ y, bb y ∂μ = (K * (A * 8 ^ r) * ∫ y, bb y ∂μ) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) b0

theorem bound (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) {p q : Fin n} (hpq : p ≠ q) (L : List CharacterEntry) (R : ℝ) : ∀ (j : ℕ) (c : 𝕜 × 𝕜 → ℂ), IsSmoothAnnulusCutoff c →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B, PBk j f B →
      ∀ t, ‖iteratedFDeriv ℝ j (FibreIntegral₃ μ (fun v => c v * hv p q f v)) t‖ ≤ C * B := by
  intro j
  induction j with
  | zero =>
    intro c hc
    obtain ⟨C, c0, h⟩ := base μ k3 hpq L R c hc
    exact ⟨C, c0, fun M hM f hf B hB t => by rw [norm_iteratedFDeriv_zero]; exact h M hM f hf B hB t⟩
  | succ j ih =>
    intro c hc
    choose Cs cs0 hCs using fun x : Bool × Option (Fin n × Fin n × Bool) => ih (cc p q c x.1 x.2) (annulusCutoff_derivedCoefficient p q hc x.1 x.2)
    refine ⟨∑ x, ‖ScaledReOrIm 𝕜 x.1‖ * Cs x, Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (cs0 x), fun M hM f hf B hB t => ?_⟩
    have sf : Sm f := hf.1
    have sg : ∀ o, Sm (gg f o) := fun o => (gg_mem_II k1d hf o).1
    have e1 : fderiv ℝ (FibreIntegral₃ μ (fun v => c v * hv p q f v)) =
        fun t => ∑ x : Bool × Option (Fin n × Fin n × Bool), (ScaledReOrIm 𝕜 x.1 ∘ FibreIntegral₃ μ (fun v => cc p q c x.1 x.2 v * hv p q (gg f x.2) v)) t := by
      rw [Ps_fderiv μ (annulusCutoff_mul_of_smooth hpq hc sf)]
      funext t
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dH k1b hpq hc sf b, Ps_sum μ _ _ (fun o _ => annulusCutoff_mul_of_smooth hpq (annulusCutoff_derivedCoefficient p q hc b o) (sg o)), map_sum]
      rfl
    have cd : ∀ x : Bool × Option (Fin n × Fin n × Bool), ContDiff ℝ tp (FibreIntegral₃ μ (fun v => cc p q c x.1 x.2 v * hv p q (gg f x.2) v)) := fun x =>
      contDiff_fibreIntegral μ (annulusCutoff_mul_of_smooth hpq (annulusCutoff_derivedCoefficient p q hc x.1 x.2) (sg x.2))
    have jt : (j : WithTop ℕ∞) ≤ tp := by
      show ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.2 le_top
    rw [← norm_iteratedFDeriv_fderiv, e1, iteratedFDeriv_sum (fun x _ => ((ScaledReOrIm 𝕜 x.1).contDiff.comp (cd x)).of_le jt), Finset.sum_apply, Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => ?_)
    refine le_trans ((ScaledReOrIm 𝕜 x.1).norm_iteratedFDeriv_comp_left (cd x).contDiffAt jt) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCs x M hM _ (gg_mem_II k1d hf x.2) B (PBk_gg_of_PBk_succ hB x.2) t) (norm_nonneg _)

end GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
