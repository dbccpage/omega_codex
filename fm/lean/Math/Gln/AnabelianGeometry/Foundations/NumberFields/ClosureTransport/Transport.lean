import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.ClosureTransport.Ideals
noncomputable section
open Classical NumberField
namespace PadicSections.G.RationalClosureTransport
open PadicSections.G.ShimuraCanonicalModel (AuxiliaryPrimeCharacterProperty PlaceLiesOverIdeal IsFrobeniusAtValuation₂)

variable {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra ℚ Ω₁] [Algebra ℚ Ω₂]

theorem tr (e : Ω₂ ≃ₐ[ℚ] Ω₁) (l : ℕ) (h : AuxiliaryPrimeCharacterProperty Ω₁ l) : AuxiliaryPrimeCharacterProperty Ω₂ l := by
  intro K _ ψ ζ u 𝔮 𝔪 σ n hTC hO hl hζ hLy hm hu hψσ hn
  let K₁ := K.map (e : Ω₂ →ₐ[ℚ] Ω₁)
  let φ := fr e K
  have : NumberField K₁ := NumberField.of_ringEquiv (e := φ)
  let R : 𝓞 K ≃+* 𝓞 K₁ := NumberField.RingOfIntegers.mapRingEquiv φ
  have hR : ∀ c : 𝓞 K, (((R c : K₁)) : Ω₁) = e ((c : K) : Ω₂) := fun c => rfl
  have hRs : ∀ c : 𝓞 K₁, (((R.symm c : K)) : Ω₂) = e.symm ((c : K₁) : Ω₁) := fun c => by
    rw [← fr_symm_coe]; rfl
  let u₁ : ValuationSubring Ω₁ := u.comap (e.symm.toRingEquiv : Ω₁ →+* Ω₂)
  have hu₁ : ∀ x, u₁.valuation x < 1 ↔ u.valuation (e.symm x) < 1 := fun x =>
    vlt_comap u e.symm.toRingEquiv x
  have hmem₁ : ∀ x, x ∈ u₁ ↔ e.symm x ∈ u := fun x => ValuationSubring.mem_comap
  let c := cg e K
  let ψ₁ : K₁.fixingSubgroup →* ℂˣ := ψ.comp c.symm.toMonoidHom
  have hψ₁ : ∀ τ, ψ₁ τ = ψ (c.symm τ) := fun τ => rfl
  let : Algebra K K₁ := φ.toRingHom.toAlgebra
  have hTC₁ : IsTotallyComplex K₁ := NumberField.isTotallyComplex_of_algebra K K₁
  have hO₁ : IsOpen (ψ₁.ker : Set K₁.fixingSubgroup) := by
    have : (ψ₁.ker : Set K₁.fixingSubgroup) = c.symm ⁻¹' (ψ.ker : Set K.fixingSubgroup) := by
      ext τ; simp [MonoidHom.mem_ker, hψ₁]
    rw [this]
    exact hO.preimage (cg_symm_cont e K)
  have hl₁ : ψ₁ ^ l = 1 := by
    refine MonoidHom.ext fun τ => ?_
    have := congrArg (fun g : K.fixingSubgroup →* ℂˣ => g (c.symm τ)) hl
    simpa [hψ₁] using this
  have hζ₁ : IsPrimitiveRoot (φ ζ) l := hζ.map_of_injective φ.injective
  have hLy₁ : PlaceLiesOverIdeal u₁ (𝔮.map (R : 𝓞 K →+* 𝓞 K₁)) := by
    refine ⟨ideal_ne_bot R 𝔮 hLy.1, fun c' => ?_⟩
    rw [ideal_mem, ← hLy.2, hu₁, hRs]
  have hm₁ : ¬ 𝔪.map (R : 𝓞 K →+* 𝓞 K₁) ≤ 𝔮.map (R : 𝓞 K →+* 𝓞 K₁) := by
    rwa [ideal_le]
  have hu' : ∀ z, (c σ).1 z ∈ u₁ ↔ z ∈ u₁ := fun z => by
    rw [hmem₁, hmem₁, cg_apply, AlgEquiv.symm_apply_apply]
    exact hu _
  have hψσ₁ : ψ₁ (c σ) ≠ 1 := by simpa [hψ₁] using hψσ
  obtain ⟨ν₁, p, k, e', u'₁, σ'₁, 𝔮'₁, 𝔞₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    h K₁ ψ₁ (φ ζ) u₁ (𝔮.map (R : 𝓞 K →+* 𝓞 K₁)) (𝔪.map (R : 𝓞 K →+* 𝓞 K₁)) (c σ) n
      hTC₁ hO₁ hl₁ hζ₁ hLy₁ hm₁ hu' hψσ₁ hn
  refine ⟨R.symm ν₁, p, k, e', u'₁.comap (e.toRingEquiv : Ω₂ →+* Ω₁), c.symm σ'₁,
    𝔮'₁.map (R.symm : 𝓞 K₁ →+* 𝓞 K), 𝔞₁.map (R.symm : 𝓞 K₁ →+* 𝓞 K), ?_, ?_, ?_, h4, ?_, h6, h7, ?_⟩
  · exact fun h0 => h1 (R.symm.injective (by rw [h0, map_zero]))
  · have := (ideal_mem R 𝔪 (ν₁ - 1)).mp h2
    simpa [map_sub, map_one] using this
  · obtain ⟨hp, hpv, hz⟩ := h3
    refine ⟨hp, ?_, fun z hz' => ?_⟩
    · rw [vlt_comap]
      simpa using hpv
    · rw [vlt_comap]
      have hz1 : e z ∈ u'₁ := ValuationSubring.mem_comap.mp hz'
      have := hz (e z) hz1
      convert this using 2
      rw [map_sub, map_pow, cg_symm_apply]
      simp
  · refine ⟨ideal_ne_bot R.symm _ h5.1, fun c' => ?_⟩
    rw [ideal_mem, RingEquiv.symm_symm, ← h5.2, vlt_comap]
    exact Iff.rfl
  · have := congrArg (Ideal.map (R.symm : 𝓞 K₁ →+* 𝓞 K)) h8
    simp only [Ideal.map_span, Set.image_singleton, Ideal.map_mul, Ideal.map_pow,
      Ideal.map_of_equiv, RingEquiv.coe_toRingHom] at this
    exact this

end PadicSections.G.RationalClosureTransport
