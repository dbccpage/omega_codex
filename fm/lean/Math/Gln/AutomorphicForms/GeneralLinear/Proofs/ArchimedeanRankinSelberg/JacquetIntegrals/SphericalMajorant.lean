import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.SphericalBlockFactorization

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

def SphericalExponentList (n : ℕ) (E : ℕ → ℝ) : List CharacterEntry := List.ofFn fun i : Fin n => ((0 : ℤ), (E i.val : ℂ))

def TT (μ : Measure ℝ) (n : ℕ) (f : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : ℝ≥0∞ := ∫⁻ z, ‖f (wl n * nN z * g)‖ₑ ∂(Measure.pi fun _ => μ)

theorem le_getD (n : ℕ) (E : ℕ → ℝ) (k : ℕ) (hk : k < n) : (SphericalExponentList n E).getD k 0 = ((0 : ℤ), (E k : ℂ)) := by
  unfold SphericalExponentList
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]

theorem ms {n : ℕ} {L : List CharacterEntry} {f : GL (Fin n) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L) (g : GL (Fin n) ℝ) :
    Measurable fun z : {p : Fin n × Fin n // p.1 < p.2} → ℝ => ‖f (wl n * nN z * g)‖ₑ := by
  have h1 : Continuous f := GeneralLinearForms.Proofs₂.ModulusPowerProductNorm.f_cont f hf.1
  have h2 : Continuous (nN : ({p : Fin n × Fin n // p.1 < p.2} → ℝ) → GL (Fin n) ℝ) := GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_cont
  exact (h1.comp ((continuous_const.mul h2).mul continuous_const)).enorm.measurable

theorem tt_eq (hgkn : UnipotentAbsIntegralTransform) (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) (n : ℕ) (E : ℕ → ℝ) {f : GL (Fin n) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) (SphericalExponentList n E))
    (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (g : GL (Fin n) ℝ) (hy : Uni y) : TT μ n f (y * dg t * g) = ENNReal.ofReal (pw n (fun k => E (n - 1 - k)) t) * TT μ n f g := by
  unfold TT
  rw [hgkn ℝ μ hμ n (SphericalExponentList n E) f hf y t g hy]
  congr 2
  unfold pw
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [le_getD n E _ (by have := i.2; omega)]; simp

theorem tt_fin (hk2 : JacquetFunctionals.St_k2) (hgk : JacquetIntegralConvergenceBound) (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) (n : ℕ) (E : ℕ → ℝ) (hE : ∀ a b, a < b → b < n → E b < E a)
    {f : GL (Fin n) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) (SphericalExponentList n E)) (hs : Sp n E f) : TT μ n f 1 ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hgk ℝ μ hμ n (SphericalExponentList n E) (by simp [SphericalExponentList]) (by
    unfold SphericalExponentList
    rw [List.pairwise_ofFn]
    intro a b hab
    simpa using hE a.val b.val hab b.2)
  have := (hC f hf ‖f 1‖ fun o ho => by rw [← one_mul o, sp_mul_right_invariant_of_uk hk2 hs 1 o ho]).1.2
  unfold TT
  simp only [mul_one]
  exact this.ne

theorem tt_ne (hk2 : JacquetFunctionals.St_k2) (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) (n : ℕ) (E : ℕ → ℝ)
    {f : GL (Fin n) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) (SphericalExponentList n E)) (hs : Sp n E f) : TT μ n f 1 ≠ 0 := by
  unfold TT
  intro h
  rw [lintegral_eq_zero_iff (ms hf 1)] at h
  obtain ⟨z, hz⟩ := h.exists
  exact spherical_ne_zero hk2 hs _ (by simpa using hz)

theorem TT_unitary_eq_TT_one (hk2 : JacquetFunctionals.St_k2) (μ : Measure ℝ) (n : ℕ) (E : ℕ → ℝ) {f : GL (Fin n) ℝ → ℂ} (hs : Sp n E f) (o : GL (Fin n) ℝ) (ho : IsUnitaryGL o) :
    TT μ n f o = TT μ n f 1 := by
  unfold TT
  simp only [sp_mul_right_invariant_of_uk hk2 hs _ o ho, mul_one]

theorem psi (hk2 : JacquetFunctionals.St_k2) (hgkn : UnipotentAbsIntegralTransform) (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) (n₁ n₂ : ℕ) (E' E₁ E₂ F : ℕ → ℝ)
    (h1 : ∀ i, i < n₁ → E' i = E₁ i - (n₂ : ℝ) / 2) (h2 : ∀ k, k < n₂ → E' (n₁ + k) = E₂ k + (n₁ : ℝ) / 2)
    (h3 : ∀ i, i < n₁ → F i = E₁ (n₁ - 1 - i) - (n₂ : ℝ) / 2) (h4 : ∀ k, k < n₂ → F (n₁ + k) = E₂ (n₂ - 1 - k) + (n₁ : ℝ) / 2)
    {f' : GL (Fin (n₁ + n₂)) ℝ → ℂ} {s₁ : GL (Fin n₁) ℝ → ℂ} {s₂ : GL (Fin n₂) ℝ → ℂ} (hf : Sp (n₁ + n₂) E' f') (hs₁ : Sp n₁ E₁ s₁) (hs₂ : Sp n₂ E₂ s₂)
    (m₁ : s₁ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁) (SphericalExponentList n₁ E₁)) (m₂ : s₂ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₂) (SphericalExponentList n₂ E₂))
    (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ) (hy : Uni y) (ho : IsUnitaryGL o) :
    ∫⁻ p : ({p : Fin n₁ × Fin n₁ // p.1 < p.2} → ℝ) × ({p : Fin n₂ × Fin n₂ // p.1 < p.2} → ℝ),
      ‖f' (bl (wl n₁ * nN p.1) (wl n₂ * nN p.2) * (y * dg t * o))‖ₑ ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) =
      ENNReal.ofReal (pw (n₁ + n₂) F t) * (TT μ n₁ s₁ 1 * TT μ n₂ s₂ 1) := by
  obtain ⟨y₁, y₂, a1, a2, a3⟩ := blk hk2 n₁ n₂ E' E₁ E₂ h1 h2 hf hs₁ hs₂ y hy
  simp only [a3 _ _ t o ho, enorm_mul]
  rw [lintegral_prod_mul (ms m₁ _).aemeasurable (ms m₂ _).aemeasurable]
  have b1 := tt_eq hgkn μ hμ n₁ E₁ m₁ y₁ (fun i => t (Fin.castAdd n₂ i)) 1 a1
  have b2 := tt_eq hgkn μ hμ n₂ E₂ m₂ y₂ (fun k => t (Fin.natAdd n₁ k)) 1 a2
  unfold TT at b1 b2 ⊢
  rw [b1, b2]
  conv_rhs => rw [← ac_eta t, pw_addCases n₁ n₂ F (fun k => E₁ (n₁ - 1 - k)) (fun k => E₂ (n₂ - 1 - k)) h3 h4,
    ENNReal.ofReal_mul (torusPower_pos _ _ _).le]
  ring

end GeneralLinearForms.Proofs₂.JacquetIntegralConvergence
