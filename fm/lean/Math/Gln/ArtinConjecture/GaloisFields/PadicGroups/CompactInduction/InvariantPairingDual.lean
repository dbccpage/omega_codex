import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InvariantPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InducedSpace
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PairingCompactInductionDual
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem one_mem_centerMulCompact : (1 : x.G n) ∈ CenterMulIntegralPoints x n := (ZKs x n).one_mem

theorem value_eq (L : Lam x n) (σ₁ σ₂ : LocalCorrespondence.Irr x n) (T : σ₁.V →ₗ[ℂ] (x.G n → L.V))
    (B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) (T₂ : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V))
    (hr : Set.range T = cIndSet L) (hT : ∀ g a h, T (σ₁.π g a) h = T a (h * g))
    (hS : ∀ (a : σ₁.V) (b : σ₂.V) (C : Finset (x.G n)),
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B a b = ∑ c ∈ C, T₂ b c (T a c))
    (b : σ₂.V) (g : x.G n) (v : L.V) :
    ∃ a : σ₁.V, (∀ h, T a h ≠ 0 → h ∈ CenterMulIntegralPoints x n) ∧ T₂ b g v = B (σ₁.π g⁻¹ a) b := by
  obtain ⟨a, ha⟩ : CosetSupportedFunction L v ∈ Set.range T := hr ▸ Fa_mem_cIndSet L v
  have hs : ∀ h, T a h ≠ 0 → h ∈ CenterMulIntegralPoints x n := by
    intro h hh
    by_contra hn
    exact hh (by rw [ha]; exact if_neg hn)
  refine ⟨a, hs, ?_⟩
  rw [hS (σ₁.π g⁻¹ a) b {g} (by
      intro c hc c' hc' hne
      exact absurd ((Finset.mem_singleton.1 hc).trans (Finset.mem_singleton.1 hc').symm) hne)
    (fun h hh => ⟨g, Finset.mem_singleton_self g, h * g⁻¹, hs _ (by rwa [hT] at hh), by group⟩),
    Finset.sum_singleton, hT, mul_inv_cancel, ha]
  simp [CosetSupportedFunction, one_mem_centerMulCompact, L.one]

end ArtinGaloisProofs.PairingCompactInductionDual

open LocalCorrespondence ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b in
theorem ArtinGalois.EllipticWhittakerLocal.d4PairJoin_holds : ArtinGalois.EllipticWhittakerLocal.D4PairJoin := by
  unfold ArtinGalois.EllipticWhittakerLocal.D4PairJoin PairCIndSt
  intro hPM hCS hID x n e ϖ ψ₀ β L σ₁ σ₂ T B hn he hϖ hψ hβ hL hTi hTr hTe hB hBi
  obtain ⟨T₂, hi, hE, hK, hsm, hsum⟩ := hPM x n L σ₁ σ₂ T B hn hTi hTr hTe hB hBi
  refine ⟨T₂, hi, ?_, hE, hsum⟩
  have hsub : Set.range T₂ ⊆ cIndDSet L := by
    rintro f ⟨b, rfl⟩
    refine ⟨hK b, ?_, hsm b⟩
    obtain ⟨ϖ', m, hϖ', hm⟩ := hsm b
    have hlam : ∀ (X : IntegralLocalMatrix x n) (h : x.G n), InCongruenceSubgroup₂ ϖ m X h → ∀ a, B.flip b (σ₁.π h a) = B.flip b a := by
      intro X h hX a
      obtain ⟨Y, hY⟩ := levelCongruenceSet_subset hϖ hϖ' (le_refl m) ⟨X, hX⟩
      have hb : σ₂.π h b = b := hi (funext fun y => by rw [hE, hm Y h y hY])
      rw [LinearMap.flip_apply, LinearMap.flip_apply]
      conv_rhs => rw [← hBi h a b, hb]
    obtain ⟨C, hC⟩ := hCS x n e ϖ ψ₀ β L σ₁ T (B.flip b) m hn he hϖ hψ hβ hL hTi hTr hTe hlam
    refine ⟨C, fun g hg => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, T₂ b g v ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hg (LinearMap.ext hne)
    obtain ⟨a, hs, ha⟩ := ArtinGaloisProofs.PairingCompactInductionDual.value_eq L σ₁ σ₂ T B T₂ hTr hTe hsum b g v
    exact hC g a hs (by rw [LinearMap.flip_apply, ← ha]; exact hv)
  refine hID x n e ϖ ψ₀ β L _ hn he hϖ hψ hβ hL hsub ?_ ?_ ?_ ?_
  · obtain ⟨b, hb⟩ : ∃ b : σ₂.V, b ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hB (LinearMap.ext fun a => LinearMap.ext fun b => by rw [hne b]; simp)
    exact ⟨T₂ b, ⟨b, rfl⟩, fun h => hb (hi (by rw [h, map_zero]))⟩
  · rintro f ⟨a, rfl⟩ f' ⟨a', rfl⟩
    exact ⟨a + a', map_add _ _ _⟩
  · rintro c f ⟨a, rfl⟩
    exact ⟨c • a, map_smul _ _ _⟩
  · rintro f ⟨a, rfl⟩ h
    exact ⟨σ₂.π h a, funext fun g => hE h a g⟩
