import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitMean
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence SymplecticTransfer AdelicSymplecticBasics
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeasureDatumIndependence
variable {x : LocalCorrespondence.LF}

theorem exists_unipotentQuotientIntegral_eq_mul (D D' : Ms x) (m : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : x.G m → ℂ, iwasawaIntegral₂ D' f = c * iwasawaIntegral₂ D f := by
  have : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO x.v m) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ m)
  have : SecondCountableTopology (x.G m) := by
    have : SecondCountableTopology (Fv x.F x.v) := inferInstance
    exact glSecondCountable
  have : SecondCountableTopology (RamanujanSelberg.KO x.v m) := secondCountable_subgroup _
  have := D.haarK m
  have := D'.haarK m
  obtain ⟨c, c0, hc⟩ := haar_eq_smul (D'.dk m) (D.dk m)
  refine ⟨(c : ℂ), by exact_mod_cast c0, fun f => ?_⟩
  rw [iwasawaIntegral₂, iwasawaIntegral₂, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  set d : Fin m → x.K := fun i => (D'.ϖ ^ a i * (D.ϖ ^ a i)⁻¹ : x.Kˣ).val with hd
  have hn : ∀ i, ‖d i‖ = 1 := fun i => by
    simp [hd, Units.val_zpow_eq_zpow_val, ArtinGaloisProofs.GodementJacquetCases.norm_pi D, ArtinGaloisProofs.GodementJacquetCases.norm_pi D']
    exact inv_mul_cancel₀ (zpow_ne_zero _ (zero_lt_one.trans (one_lt_residueCard₇ x.v)).ne')
  have h0 : (diagonal d).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _
  have hk : GeneralLinearGroup.mkOfDetNeZero (diagonal d) h0 ∈ RamanujanSelberg.KO x.v m := by
    rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq, mem_integralGL_iff_norm_det]
    refine ⟨fun i j => ?_, ?_⟩
    · show ‖diagonal d i j‖ ≤ 1
      by_cases h : i = j
      · subst h; simp [hn]
      · simp [h]
    · show ‖(diagonal d).det‖ = 1
      simp [det_diagonal, norm_prod, hn]
  have e : ∀ k : RamanujanSelberg.KO x.v m, ev f (diagonal (fun i => (D'.ϖ ^ a i).val) * k.1.val) =
      ev f (diagonal (fun i => (D.ϖ ^ a i).val) *
        ((⟨_, hk⟩ : RamanujanSelberg.KO x.v m) * k).1.val) := fun k => by
    congr 1
    show _ = _ * (diagonal d * k.1.val)
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext i
    rw [hd, ← Units.val_mul, mul_comm (D.ϖ ^ a i), inv_mul_cancel_right]
  simp only [e]
  rw [integral_mul_left_eq_self (μ := D'.dk m)
    (fun k : RamanujanSelberg.KO x.v m => ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val)), hc, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul]
  ring

theorem quot_smul {c : ℂ} {P Ψ e : ℂ → ℂ} (h : Quot x P Ψ e) : Quot x P (c • Ψ) (c • e) := by
  obtain ⟨⟨p, N, hp⟩, r, hr⟩ := h
  refine ⟨⟨Polynomial.C c * p, N, fun s => ?_⟩, r, fun s hs => ?_⟩
  · simp [mul_assoc, hp]
  · simp [hr s hs, mul_assoc]

def scale (c : ℂ) (I : Set ((ℂ → ℂ) × (ℂ → ℂ))) : Set ((ℂ → ℂ) × (ℂ → ℂ)) := (c • ·) '' I

theorem functionalEquation_scale {c : ℂ} (hc : c ≠ 0) {I : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε : ℂ → ℂ} (h : HasLocalFactors x I P Pd ε) :
    HasLocalFactors x (scale c I) P Pd ε := by
  obtain ⟨⟨Ψ₁, h₁, q₁⟩, ⟨Ψ₂, h₂, q₂⟩, h₃⟩ := h
  have sp : ∀ (g : (ℂ → ℂ) × (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ)),
      Submodule.span ℂ (g '' I) ≤ Submodule.span ℂ (g '' scale c I) := fun g => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Ψ, hΨ, rfl⟩
    have : g (c • Ψ) ∈ Submodule.span ℂ (g '' scale c I) := Submodule.subset_span ⟨_, ⟨Ψ, hΨ, rfl⟩, rfl⟩
    simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ this
  refine ⟨⟨Ψ₁, sp (LinearMap.fst ℂ _ _) h₁, q₁⟩, ⟨Ψ₂, sp (LinearMap.snd ℂ _ _) h₂, q₂⟩, ?_⟩
  rintro _ ⟨Ψ, hΨ, rfl⟩
  obtain ⟨e, e', a, b, hee⟩ := h₃ Ψ hΨ
  refine ⟨c • e, c • e', quot_smul a, quot_smul b, fun s => ?_⟩
  simp [hee s]; ring

theorem zetaIntegral_eq_smul {D D' : Ms x} {m : ℕ} {c : ℂ} (hdx : D'.dx = D.dx) (h : ∀ f : x.G m → ℂ, iwasawaIntegral₂ D' f = c * iwasawaIntegral₂ D f)
    {n : ℕ} (j : ℕ) (W : x.G n → ℂ) (W' : x.G m → ℂ) : RankinSelbergIntegralLowerRank D' j W W' = c • RankinSelbergIntegralLowerRank D j W W' := by
  funext s
  simp only [RankinSelbergIntegralLowerRank, hdx, h, Pi.smul_apply, smul_eq_mul]

theorem equalRankZetaIntegral_eq_smul {D D' : Ms x} {m : ℕ} {c : ℂ} (h : ∀ f : x.G (m + 1) → ℂ, iwasawaIntegral₂ D' f = c * iwasawaIntegral₂ D f)
    (W W' : x.G (m + 1) → ℂ) (φ : (Fin (m + 1) → x.K) → ℂ) : RankinSelbergIntegralEqualRank D' W W' φ = c • RankinSelbergIntegralEqualRank D W W' φ := by
  funext s
  simp only [RankinSelbergIntegralEqualRank, h, Pi.smul_apply, smul_eq_mul]

theorem le_mono {D D' : Ms x} (hψ : D'.ψ = D.ψ) (hdx : D'.dx = D.dx) {n m : ℕ} (σ : Irr x n) (τ : Irr x m)
    {P Pd ε : ℂ → ℂ} (h : HasLocalLAndEpsilonFactors D σ τ P Pd ε) : HasLocalLAndEpsilonFactors D' σ τ P Pd ε := by
  obtain ⟨c, c0, hc⟩ := exists_unipotentQuotientIntegral_eq_mul D D' m
  refine fun ω hω => ⟨fun hmn => ?_, fun k hn hm => ?_⟩
  · convert functionalEquation_scale c0 ((h ω hω).1 hmn) using 1
    ext Ψ
    simp only [scale, Set.mem_image, Set.mem_ofPred_eq, hψ, zetaIntegral_eq_smul hdx hc]
    constructor
    · rintro ⟨W, hW, W', hW', rfl⟩
      exact ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
    · rintro ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
      exact ⟨W, hW, W', hW', rfl⟩
  · subst hn; subst hm
    have hh : ∀ φ, hat D' φ = hat D (n := k + 1) φ := fun φ => by funext b; simp only [hat, hψ, hdx]
    convert functionalEquation_scale c0 ((h ω hω).2 k rfl rfl) using 1
    ext Ψ
    simp only [scale, Set.mem_image, Set.mem_ofPred_eq, hψ, hh, equalRankZetaIntegral_eq_smul hc]
    constructor
    · rintro ⟨W, hW, W', hW', φ, a, b, rfl⟩
      exact ⟨_, ⟨W, hW, W', hW', φ, a, b, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨W, hW, W', hW', φ, a, b, rfl⟩, rfl⟩
      exact ⟨W, hW, W', hW', φ, a, b, rfl⟩

theorem le_eq {D D' : Ms x} (hψ : D'.ψ = D.ψ) (hdx : D'.dx = D.dx) {n m : ℕ} (σ : Irr x n) (τ : Irr x m) :
    HasLocalLAndEpsilonFactors D' σ τ = HasLocalLAndEpsilonFactors D σ τ := by
  funext P Pd ε
  exact propext ⟨le_mono hψ.symm hdx.symm σ τ, le_mono hψ hdx σ τ⟩

end ArtinGaloisProofs.MeasureDatumIndependence

theorem ArtinGalois.EllipticWhittakerLocal.gammaIndependenceClaim_holds : ArtinGalois.EllipticWhittakerLocal.GammaIndependenceClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.GammaIndependenceClaim ArtinGalois.EllipticWhittakerLocal.GammaIndependentOfMeasureDatum
  intro x D D' hψ hdx n m σ τ s
  exact congrArg (fun A : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop =>
    if h : ∃ P Pd ε : ℂ → ℂ, A P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε then
      h.choose_spec.choose_spec.choose s * h.choose s / h.choose_spec.choose (1 - s) else 0)
    (ArtinGaloisProofs.MeasureDatumIndependence.le_eq hψ hdx σ τ)
