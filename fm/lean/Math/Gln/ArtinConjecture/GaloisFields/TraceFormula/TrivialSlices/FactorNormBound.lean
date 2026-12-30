import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.CentralInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Ks
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem inv_conj (z : (RamanujanSelberg.Ad k)ˣ) (hz : z.val * g.c z.val = 1) : (z⁻¹).val * g.c (z⁻¹).val = 1 := by
  calc (z⁻¹).val * g.c (z⁻¹).val = (z⁻¹).val * g.c (z⁻¹).val * (z.val * g.c z.val) := by rw [hz, mul_one]
    _ = ((z⁻¹).val * z.val) * g.c ((z⁻¹).val * z.val) := by rw [map_mul]; ring
    _ = 1 := by rw [Units.inv_mul, map_one, one_mul]

theorem pow_conj (z : (RamanujanSelberg.Ad k)ˣ) (hz : z.val * g.c z.val = 1) (m : ℕ) : (z ^ m).val * g.c (z ^ m).val = 1 := by
  rw [Units.val_pow_eq_pow_val, map_pow, ← mul_pow, hz, one_pow]

theorem fac_le_one (hC : ConjStd) (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (T₀ : RamanujanSelberg.G k (2 * n + 1))
    (hT : g.bar T₀ = T₀) (v : (places k).V) (hT1 : cpt v.1 T₀ = 1) (hT2 : cpt (conjOf v.1) T₀ = 1)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) (hD : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S E₀ T₀ i μ D)
    (hvS : v ∉ (W0 T Tw n gc).S) (hvE : v ∉ E₀) (hμ : ∀ p ∈ μ.support, pl p ≠ v)
    (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) : ‖fac g D v s‖ ≤ 1 := by
  have key := fun s hs => fac_key g hC S E₀ T₀ hT v hT1 hT2 i μ D hD hvS hvE hμ s hs
  by_cases h0 : fac g D v s = 0
  · rw [h0, norm_zero]; exact zero_le_one
  obtain ⟨z, hz, k1, k2⟩ := (key s hs).1 h0
  have hkk : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) := inS_scalar_mul_of_norm_one g hC z hz hs
  have hfk : fac g D v (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) = 1 := (key _ hkk).2 k1
  by_cases hsp : (places k).split v
  · obtain ⟨f, -, -, hP, hB, -⟩ := hD
    obtain ⟨-, -, hsp', -⟩ := hP
    obtain ⟨ω, E, htest, -⟩ := hsp' v hsp
    obtain ⟨B, hBd⟩ := hB v
    set w' := (g.Qs v hsp).w with hw'
    have equi : ∀ (y : (RamanujanSelberg.Ad k)ˣ) (k0 : RamanujanSelberg.G k (2 * n + 1)), fac g D v (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) y * k0) =
        (ω (Units.map (pw w').toMonoidHom y) : ℂ) * fac g D v k0 := by
      intro y k0
      unfold fac
      rw [dif_pos hsp, dif_pos hsp, component_scalar_mul₂]
      exact htest.2.2 (Units.map (pw w').toMonoidHom y) _
    set x := ‖(ω (Units.map (pw w').toMonoidHom z) : ℂ)‖ with hx
    have hxpos : 0 < x := norm_pos_iff.2 (Units.ne_zero _)
    have hpow : ∀ m : ℕ, x ^ m ≤ B := by
      intro m
      have hin : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) (z ^ m) * (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)) := inS_scalar_mul_of_norm_one g hC _ (pow_conj g z hz m) hkk
      have := hBd _ hin
      change ‖fac g D v _‖ ≤ B at this
      rw [equi, hfk, mul_one] at this
      simpa [map_pow, hx, Units.val_pow_eq_pow_val, norm_pow] using this
    have hpow' : ∀ m : ℕ, x⁻¹ ^ m ≤ B := by
      intro m
      have hin : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) ((z⁻¹) ^ m) * (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)) :=
        inS_scalar_mul_of_norm_one g hC _ (pow_conj g z⁻¹ (inv_conj g z hz) m) hkk
      have := hBd _ hin
      change ‖fac g D v _‖ ≤ B at this
      rw [equi, hfk, mul_one] at this
      simpa [map_pow, map_inv, hx, Units.val_pow_eq_pow_val, norm_pow, norm_inv] using this
    have hx1 := pow_bdd_one hxpos hpow hpow'
    have e1 := equi z s
    rw [hfk] at e1
    have e2 := congrArg norm e1
    rw [norm_one, norm_mul, ← hx, hx1, one_mul] at e2
    rw [← e2]
  · have hc : conjOf v.1 = v.1 := by by_contra hne; exact hsp hne
    have hn := norm_z g hC z hz v.1
    rw [hc] at hn
    have hα : ‖pw v.1 z.val‖ = 1 := by
      have := norm_nonneg (pw v.1 z.val); nlinarith
    have hk := mem_KO_of_smul_mem_KO v.1 (cpt v.1 s) (cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)) (pw v.1 z.val) hα (component_scalar_mul₂ v.1 z s) k1
    rw [(key s hs).2 hk, norm_one]
end Ks
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
