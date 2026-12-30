import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalPeriods.CompactAverage
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SphericalLine₂
open ArtinGalois.EllipticWhittakerLocal

theorem core {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QL G) {m : ℕ} (σ : LocalCorrespondence.Irr Q.x (m + 1))
    (hP : ∀ X ∈ σ.Wh Q.Dx.ψ, ∀ Y ∈ σ.Wh Q.Dx.ψ, ∀ c : ℂ, Q.per (X + c • Y) = Q.per X + c * Q.per Y)
    (hK : ∀ X ∈ σ.Wh Q.Dx.ψ, ∀ Y ∈ σ.Wh Q.Dx.ψ, ∀ Z ∈ σ.Wh Q.Dx.ψ, ∀ c : ℂ,
      Q.kirillovProduct₂ (X + c • Y) Z = Q.kirillovProduct₂ X Z + c * Q.kirillovProduct₂ Y Z)
    (hI : ∀ X ∈ σ.Wh Q.Dx.ψ, ∀ Y ∈ σ.Wh Q.Dx.ψ, ∀ a : Q.x.G (m + 1), Q.kirillovProduct₂ (Q.tr a X) (Q.tr a Y) = Q.kirillovProduct₂ X Y)
    (t : Q.x.G (m + 1)) (W : Q.x.G (m + 1) → ℂ) (hW : ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.SphAt Q σ t W)
    (X : Q.x.G (m + 1) → ℂ) (hX : X ∈ σ.Wh Q.Dx.ψ) :
    (∫ u, Q.per (Q.tr u.1 X) ∂(ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1))) * Q.kirillovProduct₂ W W = Q.kirillovProduct₂ X W * Q.per W := by
  obtain ⟨hWw, hWK, hW1⟩ := hW
  obtain ⟨Λ', b, hΛ', rfl⟩ := hWw
  obtain ⟨Λ, a, hΛ, rfl⟩ := hX
  have hΛ'0 : Λ' ≠ 0 := by
    rintro rfl
    simp at hW1
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hW1
  obtain ⟨d, hd⟩ := ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds Q.x Q.Dx.ψ Q.Dx.cont Q.Dx.ne (m + 1) σ Λ' Λ hΛ' hΛ hΛ'0
  let wf : σ.V → Q.x.G (m + 1) → ℂ := fun v g => Λ' (σ.π g v)
  have mem : ∀ v, wf v ∈ σ.Wh Q.Dx.ψ := fun v => ⟨Λ', v, hΛ', rfl⟩
  have hX' : (fun g => Λ (σ.π g a)) = wf (d • a) := by
    funext g
    simp [wf, hd]
  have hWf : (fun g => Λ' (σ.π g b)) = wf b := rfl
  rw [hX', hWf]
  have lin : ∀ v w (c : ℂ), wf (v + c • w) = wf v + c • wf w := by
    intro v w c
    funext g
    simp [wf]
  let P : σ.V →ₗ[ℂ] ℂ :=
    { toFun := fun v => Q.per (wf v)
      map_add' := fun v w => by
        have := hP _ (mem v) _ (mem w) 1
        rw [one_smul, one_mul] at this
        rw [← this, ← one_smul ℂ (wf w), ← lin, one_smul]
      map_smul' := fun c v => by
        have h0 := hP _ (mem 0) _ (mem 0) 1
        rw [← lin, one_smul, add_zero, one_mul] at h0
        have hz : Q.per (wf 0) = 0 := by linear_combination -h0
        have := hP _ (mem 0) _ (mem v) c
        rw [← lin, zero_add, hz, zero_add] at this
        simpa using this }
  let Kr : σ.V →ₗ[ℂ] ℂ :=
    { toFun := fun v => Q.kirillovProduct₂ (wf v) (wf b)
      map_add' := fun v w => by
        have := hK _ (mem v) _ (mem w) _ (mem b) 1
        rw [one_smul, one_mul] at this
        rw [← this, ← one_smul ℂ (wf w), ← lin, one_smul]
      map_smul' := fun c v => by
        have h0 := hK _ (mem 0) _ (mem 0) _ (mem b) 1
        rw [← lin, one_smul, add_zero, one_mul] at h0
        have hz : Q.kirillovProduct₂ (wf 0) (wf b) = 0 := by linear_combination -h0
        have := hK _ (mem 0) _ (mem v) _ (mem b) c
        rw [← lin, zero_add, hz, zero_add] at this
        simpa using this }
  have hbfix : ∀ u ∈ RamanujanSelberg.KO Q.x.v (m + 1), σ.π u b = b := by
    intro u hu
    have hinv : ∀ g, Λ' (σ.π g (σ.π u b)) = Λ' (σ.π g b) := fun g => by
      have := hWK g u (norm_entry_le_one_of_mem_integralGL₅ hu) (norm_entry_le_one_of_mem_integralGL₅ (inv_mem hu))
      simp only [map_mul] at this
      exact this
    let S : Submodule ℂ σ.V :=
      { carrier := {v | ∀ g, Λ' (σ.π g v) = 0}
        add_mem' := fun {v w} hv hw g => by simp [hv g, hw g]
        zero_mem' := fun g => by simp
        smul_mem' := fun c v hv g => by simp [hv g] }
    have hS : ∀ h, ∀ ξ ∈ S, σ.π h ξ ∈ S := fun h ξ hξ g => by
      have := hξ (g * h)
      simpa [map_mul] using this
    rcases (ArtinGaloisProofs.FlathLocalFixedLines.irred σ).2 S hS with h | h
    · have hm : σ.π u b - b ∈ S := fun g => by simp [map_sub, hinv g]
      rw [h, Submodule.mem_bot] at hm
      exact sub_eq_zero.1 hm
    · exfalso
      have hm : b ∈ S := h ▸ Submodule.mem_top
      have := hm t
      simp only at hW1
      rw [this] at hW1
      exact zero_ne_one hW1
  letI mK : MeasurableSpace (RamanujanSelberg.KO Q.x.v (m + 1)) :=
    LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO Q.x (m + 1)
  haveI : BorelSpace (RamanujanSelberg.KO Q.x.v (m + 1)) := ⟨rfl⟩
  haveI : CompactSpace (RamanujanSelberg.KO Q.x.v (m + 1)) := compactSpace_integralGL₂
  haveI : IsProbabilityMeasure (ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1)) := isProbabilityMeasure_normalized_dk Q.Dx
  haveI : (Q.Dx.dk (m + 1)).IsHaarMeasure := Q.Dx.haarK (m + 1)
  haveI : (ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1)).IsMulLeftInvariant := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers
    infer_instance
  set a' := d • a
  have hloc : IsLocallyConstant (fun u : RamanujanSelberg.KO Q.x.v (m + 1) => σ.π u.1 a') := by
    rw [IsLocallyConstant.iff_exists_open]
    intro u
    refine ⟨{u' | u.1⁻¹ * u'.1 ∈ {g | σ.π g a' = a'}},
      (σ.smooth a').preimage (continuous_const.mul continuous_subtype_val), by simp, fun u' hu' => ?_⟩
    have h1 : σ.π (u.1 * (u.1⁻¹ * u'.1)) a' = σ.π u.1 a' := by
      rw [map_mul, Module.End.mul_apply, hu']
    simpa using h1
  obtain ⟨y, hy⟩ := avg_exists (ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1)) _ hloc
  have hyfix : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup Q.w (Fin (m + 1)), σ.π u y = y := by
    intro u hu
    rw [← (RamanujanSelberg.hkL k (m + 1) Q.w).1] at hu
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro L
    rw [map_sub, sub_eq_zero]
    have e1 := hy (L ∘ₗ σ.π u)
    rw [LinearMap.comp_apply] at e1
    rw [e1, hy L]
    have h2 := integral_mul_left_eq_self (μ := ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1))
      (fun k : RamanujanSelberg.KO Q.x.v (m + 1) => L (σ.π k.1 a')) ⟨u, hu⟩
    rw [← h2]
    congr 1
    funext k
    simp [map_mul]
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.FlathLocalFixedLines.sph_line σ b y hb0
    (fun u hu => hbfix u (by rwa [(RamanujanSelberg.hkL k (m + 1) Q.w).1])) hyfix
  have hper : ∫ u, Q.per (Q.tr u.1 (wf a')) ∂(ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1)) = c * Q.per (wf b) := by
    have e : ∀ u : RamanujanSelberg.KO Q.x.v (m + 1), Q.per (Q.tr u.1 (wf a')) = P (σ.π u.1 a') := fun u => by
      show Q.per (fun g => Λ' (σ.π (g * u.1) a')) = Q.per (wf (σ.π u.1 a'))
      congr 1
      funext g
      simp [wf, map_mul]
    simp only [e]
    rw [← hy P, hc, map_smul, smul_eq_mul]
    rfl
  have hkir : Q.kirillovProduct₂ (wf a') (wf b) = c * Q.kirillovProduct₂ (wf b) (wf b) := by
    have e : ∀ u : RamanujanSelberg.KO Q.x.v (m + 1), Kr (σ.π u.1 a') = Q.kirillovProduct₂ (wf a') (wf b) := fun u => by
      have hb' : Q.tr u.1 (wf b) = wf b := by
        funext g
        show Λ' (σ.π (g * u.1) b) = Λ' (σ.π g b)
        rw [map_mul, Module.End.mul_apply, hbfix u.1 u.2]
      have ha' : Q.tr u.1 (wf a') = wf (σ.π u.1 a') := by
        funext g
        show Λ' (σ.π (g * u.1) a') = _
        simp [wf, map_mul]
      calc Kr (σ.π u.1 a') = Q.kirillovProduct₂ (Q.tr u.1 (wf a')) (Q.tr u.1 (wf b)) := by rw [ha', hb']; rfl
        _ = Q.kirillovProduct₂ (wf a') (wf b) := hI _ (mem a') _ (mem b) u.1
    have h3 := hy Kr
    simp only [e] at h3
    rw [integral_const, probReal_univ, one_smul] at h3
    rw [← h3, hc, map_smul, smul_eq_mul]
    rfl
  rw [hper, hkir]
  ring

end ArtinGaloisProofs.SphericalLine₂
