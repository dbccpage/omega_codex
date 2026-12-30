import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.SphericalTranslate
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SymmetricMeasurability
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable
noncomputable section
namespace ArtinGaloisProofs.UnramifiedFamily
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem pt (hU : URepSt) (hS : ShintaniCasselmanShalikaFormula) {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k)
    (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) {N : ℕ} (hN : 0 < N) (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (t : GL (Fin N) (LocalCorrespondence.lf w).K) (ht : IsDiagonalNormalizingAddChar w ψ t) (e : Fin N → ℂ) (he : ∀ i, ‖e i‖ = 1) :
    ∃ (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (v : σ.V) (W : (LocalCorrespondence.lf w).G N → ℂ),
      IsUnramifiedWithPowerSums σ (fun m => ∑ i, e i ^ m) ∧
      (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r (LocalCorrespondence.lf w) N σ).IsTemperedParameter) ∧
      IsSphericalHeckeEigenvector₃ w σ e v ∧ IsTranslatedSphericalWhittaker w ψ t e W ∧ W 1 = 1 ∧ W ∈ σ.Wh ψ ∧
      ∀ μ : Fin N → ℤ, W (cocharacterDiagonal D μ) = casselmanShalikaValue₂ w μ e := by
  obtain ⟨σ, hUn, hT, hG, v, hv⟩ := hU k w N hN e he
  obtain ⟨W0, ⟨Λ, a, hΛ, hyp324⟩, hW0⟩ := hG ψ hc h1
  have hne : ∀ i, e i ≠ 0 := fun i h => by
    have := he i
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hS1 := hS k w D N hN ψ t ht e _ hne (sphT_whittaker_translate w ψ t e σ v hv Λ hΛ)
  have h0 : Λ (σ.π 1 (σ.π t v)) ≠ 0 := by
    intro hz
    have hall := hS1.2 hz
    have hΛ0 : Λ = 0 := by
      refine irr_zero σ Λ (σ.π t v) (fun h => hv.1 ?_) hall
      rw [← inv_cancel_apply σ t v, h, map_zero]
    apply hW0
    rw [hyp324, hΛ0]
    rfl
  set c := (Λ (σ.π 1 (σ.π t v)))⁻¹ with hc_def
  have hΛ' : ∀ u : (LocalCorrespondence.lf w).G N, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b : σ.V,
      (c • Λ) (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * (c • Λ) b := by
    intro u hu hd b
    simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u hu hd b]
    ring
  have hW1 : (fun g => (c • Λ) (σ.π g (σ.π t v))) 1 = 1 := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ h0
  have hsph := sphT_whittaker_translate w ψ t e σ v hv (c • Λ) hΛ'
  refine ⟨σ, v, fun g => (c • Λ) (σ.π g (σ.π t v)), hUn, hT, hv, hsph, hW1, ⟨c • Λ, σ.π t v, hΛ', rfl⟩, ?_⟩
  intro μ
  have h2 := (hS k w D N hN ψ t ht e _ hne hsph).1 μ
  have hW1' : (c • Λ) (σ.π 1 (σ.π t v)) = 1 := hW1
  rw [hW1', one_mul] at h2
  exact h2

theorem symMeas_conj {Ω : Type} [MeasurableSpace Ω] {N : ℕ} (e : Ω → Fin N → ℂ) (he : SymMeas e) :
    SymMeas fun o i => (starRingEnd ℂ) (e o i) := by
  intro j
  have hp : ∀ o, (∏ i, (Polynomial.X - Polynomial.C ((starRingEnd ℂ) (e o i)))) =
      (∏ i, (Polynomial.X - Polynomial.C (e o i))).map (starRingEnd ℂ) := by
    intro o
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp only [hp, Polynomial.coeff_map]
  exact Complex.continuous_conj.measurable.comp (he j)

end ArtinGaloisProofs.UnramifiedFamily
