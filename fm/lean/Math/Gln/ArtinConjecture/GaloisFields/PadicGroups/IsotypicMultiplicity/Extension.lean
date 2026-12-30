import Gln.ArtinConjecture.GaloisFields.PadicGroups.IsotypicMultiplicity.Support
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.a5_e1e
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}
variable {σ : LocalCorrespondence.Irr x n} {L : Lam x n} {T : σ.V →ₗ[ℂ] (x.G n → L.V)}

theorem lift_vec (hT : Function.Injective T) (hR : Set.range T = cIndSet L)
    (hπ : ∀ g a h, T (σ.π g a) h = T a (h * g)) {e : ℕ} (he : 2 ≤ e) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {v : L.V}
    (hv : v ∈ CharacterEigenspace₂ L e ϖ ψ₀ β') : ∃ a, ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β' σ a ∧ T a 1 = v := by
  let f : x.G n → L.V := fun g => if g ∈ CenterMulIntegralPoints x n then L.ρ g v else 0
  have hf : f ∈ cIndSet L := by
    refine ⟨fun k hk g => ?_, ⟨{1}, fun g hg => ?_⟩, ?_⟩
    · by_cases hg : g ∈ CenterMulIntegralPoints x n
      · simp only [f, hg, mul_mem_ZK hk hg, if_true, L.mul k hk g hg, LinearMap.comp_apply]
      · have : k * g ∉ CenterMulIntegralPoints x n := fun h => hg (mem_ZK_of_mul_mem_left hk h)
        simp only [f, hg, this, if_false, map_zero]
    · have hgZ : g ∈ CenterMulIntegralPoints x n := by
        by_contra h
        exact hg (by simp only [f, h, if_false])
      exact ⟨1, Finset.mem_singleton_self 1, g, hgZ, (mul_one g).symm⟩
    · obtain ⟨ϖ₁, m, hϖ₁, hsm⟩ := L.smooth
      refine ⟨ϖ₁, m + 1, hϖ₁, fun X h g hh => ?_⟩
      have hhZ : h ∈ CenterMulIntegralPoints x n := mem_ZK_of_mem_KO (mem_KO_of_inKm hϖ₁ (by omega) X h hh)
      have hid : L.ρ h = LinearMap.id := hsm _ h (inKm_uniformizer_smul_of_succ hϖ₁ hh)
      by_cases hg : g ∈ CenterMulIntegralPoints x n
      · simp only [f, hg, mul_mem_ZK hg hhZ, if_true, L.mul g hg h hhZ, LinearMap.comp_apply, hid,
          LinearMap.id_apply]
      · have : g * h ∉ CenterMulIntegralPoints x n := fun H => hg (mem_ZK_of_mul_mem_right hhZ H)
        simp only [f, hg, this, if_false]
  obtain ⟨a, ha⟩ : f ∈ Set.range T := hR ▸ hf
  refine ⟨a, fun X h hh => ?_, ?_⟩
  · have hhZ : h ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm_pred hϖ he hh
    apply hT
    funext g
    rw [hπ, map_smul, Pi.smul_apply, ha]
    by_cases hg : g ∈ CenterMulIntegralPoints x n
    · simp only [f, hg, mul_mem_ZK hg hhZ, if_true, L.mul g hg h hhZ, LinearMap.comp_apply, hv X h hh, map_smul]
      rfl
    · have : g * h ∉ CenterMulIntegralPoints x n := fun H => hg (mem_ZK_of_mul_mem_right hhZ H)
      simp only [f, hg, this, if_false, smul_zero]
  · rw [ha]
    simp only [f, mem_ZK_of_mem_KO one_mem_KO₂, if_true, L.one, LinearMap.id_apply]

theorem mult_eq (hA : OnlyCenterCompactIntertwines) {e : ℕ} (he : 2 ≤ e) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} (hψ : ψ₀ ≠ 1) {β β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    (hβ : Irreducible β.charpoly) (hβ' : Irreducible β'.charpoly) (hL : L.Has e ϖ ψ₀ β)
    (hT : Function.Injective T) (hR : Set.range T = cIndSet L)
    (hπ : ∀ g a h, T (σ.π g a) h = T a (h * g)) :
    ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β' σ = Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ β') := by
  have hspan : Submodule.span ℂ {a | ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β' σ a} = isoSub e ϖ ψ₀ β' σ :=
    Submodule.span_eq (isoSub e ϖ ψ₀ β' σ)
  unfold ArtinGalois.EllipticPrimeRank.mult
  rw [hspan]
  let Φ : isoSub e ϖ ψ₀ β' σ →ₗ[ℂ] L.V :=
    (LinearMap.proj (1 : x.G n)) ∘ₗ T ∘ₗ (isoSub e ϖ ψ₀ β' σ).subtype
  have hΦ : ∀ a, Φ a = T a.1 1 := fun a => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have ha' : T a.1 1 = 0 := (hΦ a).symm.trans ha
    have h0 : T a.1 = 0 := by
      funext g
      by_cases hg : g ∈ CenterMulIntegralPoints x n
      · have := T_left hR a.1 hg 1
        rw [mul_one, ha', map_zero] at this
        exact this
      · exact supp hA he hϖ hψ hβ hβ' hL hR hπ a.2 hg
    exact Subtype.ext (hT (by rw [h0]; simp))
  have hrange : LinearMap.range Φ = CharacterEigenspace₂ L e ϖ ψ₀ β' := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩ X h hh
      rw [hΦ, ← T_left hR a.1 (mem_ZK_of_inKm_pred hϖ he hh) 1, mul_one]
      have : T a.1 h = T (σ.π h a.1) 1 := by rw [hπ, one_mul]
      rw [this, a.2 X h hh, map_smul]
      rfl
    · intro v hv
      obtain ⟨a, ha1, ha2⟩ := lift_vec hT hR hπ he hϖ hv
      exact ⟨⟨a, ha1⟩, ha2⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

end ArtinGaloisProofs.a5_e1e
