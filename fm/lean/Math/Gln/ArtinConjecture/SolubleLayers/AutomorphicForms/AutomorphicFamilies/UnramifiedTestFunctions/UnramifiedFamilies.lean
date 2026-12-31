import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.GammaMeasurable
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.ConjugateParameters
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedRepresentations.CharacterExistence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.Generic
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.Irreducible
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.QuotientParameter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.Assembly
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.SphericalVector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedRepresentations.Contragredient
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.Measurable
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable ArtinGaloisProofs.UnramifiedFamily
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace ArtinSoluble.X.Fr.Out

theorem point (hU : URepSt) (hS : ShintaniCasselmanShalikaFormula) {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k)
    (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) {N : ℕ} (hN : 0 < N) (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (t : GL (Fin N) (LocalCorrespondence.lf w).K) (ht : IsDiagonalNormalizingAddChar w ψ t) (e : Fin N → ℂ) (he : ∀ i, ‖e i‖ = 1) :
    ∃ (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (v : σ.V) (W : (LocalCorrespondence.lf w).G N → ℂ),
      (IsUnramifiedWithPowerSums σ (fun m => ∑ i, e i ^ m) ∧ σ.Generic) ∧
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
  refine ⟨σ, v, fun g => (c • Λ) (σ.π g (σ.π t v)), ⟨hUn, hG⟩, hT, hv, hsph, hW1, ⟨c • Λ, σ.π t v, hΛ', rfl⟩, ?_⟩
  intro μ
  have h2 := (hS k w D N hN ψ t ht e _ hne hsph).1 μ
  have hW1' : (c • Λ) (σ.π 1 (σ.π t v)) = 1 := hW1
  rw [hW1', one_mul] at h2
  exact h2

open ArtinGalois.AutomorphicHeckeAnalysis.URep2 in
theorem UnrFamSt_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.UnrFamSt := by
  have hU : URepSt := uRepOf_holds unramifiedCharactersExist_holds uParQ_holds uGen_holds unitary_unramified_induction_irreducible uSphI_holds OutI.llc
  intro k _ _ w D N hN t ht Ω _ e he hn
  have ht2 := normT_addChar_inv w D.ψ t ht
  have hc2 := cont_inv D.ψ D.cont
  have h12 : D.ψ⁻¹ ≠ 1 := inv_ne_one.mpr D.ne
  have hn2 : ∀ o i, ‖(starRingEnd ℂ) (e o i)‖ = 1 := fun o i => by
    rw [Complex.norm_conj]; exact hn o i
  have he2 := symMeas_conj e he
  have P1 := fun o => point hU shintaniCasselmanShalikaFormula_holds w D hN D.ψ D.cont D.ne t ht (e o) (hn o)
  have P2 := fun o => point hU shintaniCasselmanShalikaFormula_holds w D hN D.ψ⁻¹ hc2 h12 t ht2 (fun i => (starRingEnd ℂ) (e o i)) (hn2 o)
  choose τ₁ v₁ W₁ h1 using P1
  choose τ₂ v₂ W₂ h2 using P2
  refine ⟨τ₁, τ₂, W₁, W₂, fun o => ⟨(h1 o).2.2.2.1, (h2 o).2.2.2.1⟩,
    fun o => ⟨(h1 o).2.2.2.2.1, (h2 o).2.2.2.2.1⟩,
    fun o μ => ⟨(h1 o).2.2.2.2.2.2 μ, (h2 o).2.2.2.2.2.2 μ⟩, ?_, ?_,
    fun o => ⟨(h1 o).2.2.2.2.2.1, (h2 o).2.2.2.2.2.1⟩,
    fun o => uDualSt_holds k w N hN (e o) (hn o) (τ₁ o) (τ₂ o) (v₁ o) (v₂ o) (h1 o).2.2.1 (h2 o).2.2.1,
    fun o => (h1 o).1.1, ?_, ?_, ?_⟩
  · intro g₁ g₂
    exact (uMeasSt_holds k w D N hN D.ψ t ht Ω e he W₁ (fun o => ⟨(h1 o).2.2.2.1, (h1 o).2.2.2.2.2.2⟩) g₁).mul
      (uMeasSt_holds k w D N hN D.ψ⁻¹ t ht2 Ω _ he2 W₂ (fun o => ⟨(h2 o).2.2.2.1, (h2 o).2.2.2.2.2.2⟩) g₂)
  · intro a ε r hL o
    exact ⟨(h1 o).2.1 a ε r hL, (h2 o).2.1 a ε r hL⟩
  · intro D₁ D₂ r σ₁ σ₂ s
    have ne {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)
    exact (OutI.measurable_gam he (fun o i => ne (hn o i)) (fun o => (h1 o).1.2) (fun o => (h1 o).1.1) (fun o => (h1 o).2.1) D₁ r σ₁ s).mul
      (OutI.measurable_gam he2 (fun o i => ne (hn2 o i)) (fun o => (h2 o).1.2) (fun o => (h2 o).1.1) (fun o => (h2 o).2.1) D₂ r σ₂ s)
  · exact uGaugeSt_holds k w D N hN D.ψ t ht Ω e hn W₁ (fun o => ⟨(h1 o).2.2.2.1, (h1 o).2.2.2.2.2.2⟩)
  · exact uGaugeSt_holds k w D N hN D.ψ⁻¹ t ht2 Ω _ hn2 W₂ (fun o => ⟨(h2 o).2.2.2.1, (h2 o).2.2.2.2.2.2⟩)

end ArtinSoluble.X.Fr.Out
