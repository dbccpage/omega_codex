import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.IntegralPoints
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Hs
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem act_act_inv {N : ℕ} (s T : RamanujanSelberg.G k N) : g.act (g.act s T) T⁻¹ = s := by
  unfold GlobalChoices.act
  simp only [GlobalChoices.bar, map_inv]
  group

theorem cpt_act_T (hC : ConjStd) {N : ℕ} (w : RamanujanSelberg.Pl k) {T : RamanujanSelberg.G k N} (hT : g.bar T = T) (h1 : cpt w T = 1) (s : RamanujanSelberg.G k N) :
    cpt w (g.act s T) = cpt w s := by
  unfold GlobalChoices.act
  rw [hT, map_mul, map_mul, map_inv, h1]; group

def fac {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val else D.Φi v h (cpt (g.Qi v h).w s).val

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem fac_key (hC : ConjStd) (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (hT : g.bar T₀ = T₀) (v : (places k).V) (hT1 : cpt v.1 T₀ = 1) (hT2 : cpt (conjOf v.1) T₀ = 1)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D)
    (hvS : v ∉ (W0 T Tw n gc).S) (hvE : v ∉ E₀) (hμ : ∀ p ∈ μ.support, pl p ≠ v)
    (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) :
    (fac g D v s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
        cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _) ∧
      (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → fac g D v s = 1) := by
  obtain ⟨f, -, -, -, -, hl⟩ := hD
  obtain ⟨c, -, hc1, hc⟩ := hl v hvS hμ
  have hcc := hc1 hvE
  have h := hc (g.act s T₀) (ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC hs T₀)
  dsimp only at h
  rw [act_act_inv] at h
  rw [cpt_act_T g hC v.1 hT hT1] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hne => ?_, fun hk => ?_⟩
  · obtain ⟨z, hz, k1, k2⟩ := h2 hne
    refine ⟨z, hz, ?_, ?_⟩
    · rw [map_mul, cpt_act_T g hC v.1 hT hT1, ← map_mul] at k1; exact k1
    · rw [map_mul, cpt_act_T g hC (conjOf v.1) hT hT2, ← map_mul] at k2; exact k2
  · rw [← hcc]; exact h1 hk

theorem fac_eq (hC : ConjStd) (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (hT : g.bar T₀ = T₀) (v : (places k).V) (hT1 : cpt v.1 T₀ = 1) (hT2 : cpt (conjOf v.1) T₀ = 1)
    (i i' : ArtinGalois.PW.Fam Tw) (μ μ' : (places k).P →₀ ℕ) (D D' : FiniteLocalData g n) (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D)
    (hD' : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i' μ' D')
    (hvS : v ∉ (W0 T Tw n gc).S) (hvE : v ∉ E₀) (hμ : ∀ p ∈ μ.support, pl p ≠ v) (hμ' : ∀ p ∈ μ'.support, pl p ≠ v)
    (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s)
    (hKO : ∀ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 → cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ →
      cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _ → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _) :
    fac g D v s = fac g D' v s := by
  obtain ⟨a1, b1⟩ := fac_key g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ s hs
  obtain ⟨a2, b2⟩ := fac_key g hC S E₀ T₀ hT v hT1 hT2 i' μ' D' hD' hvS hvE hμ' s hs
  by_cases h1 : fac g D v s = 0
  · by_cases h2 : fac g D' v s = 0
    · rw [h1, h2]
    · obtain ⟨z, hz, k1, k2⟩ := a2 h2
      have hk := hKO z hz k1 k2
      exact absurd (b1 hk) (by rw [h1]; exact zero_ne_one)
  · obtain ⟨z, hz, k1, k2⟩ := a1 h1
    have hk := hKO z hz k1 k2
    rw [b1 hk, b2 hk]

theorem mix_Φ_eq (P : Finset (places k).V) (D D' : FiniteLocalData g n) (s : RamanujanSelberg.G k (2 * n + 1))
    (h : ∀ v ∉ P, fac g D v s = fac g D' v s) : (FiniteLocalData.mix P D' D).Φ s = D'.Φ s := by
  unfold FiniteLocalData.Φ
  apply finprod_congr
  intro v
  by_cases hv : v ∈ P
  · simp only [FiniteLocalData.mix, hv, if_true]
  · have := h v hv
    unfold fac at this
    simp only [FiniteLocalData.mix, hv, if_false]
    exact this
end Hs
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
