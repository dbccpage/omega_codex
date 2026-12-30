import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.ModulusInvariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

omit [NumberField K] in
theorem conj_eq (φ : K →+* ℂ) : (starRingEnd ℂ).comp φ = NumberField.ComplexEmbedding.conjugate φ := by
  ext x; rfl

theorem not_real (Y : Setup K N) (σ : K →+* ℂ) : ¬ NumberField.ComplexEmbedding.IsReal σ := by
  intro h
  rw [NumberField.ComplexEmbedding.isReal_iff] at h
  have := Y.typ σ
  rw [conj_eq, h] at this
  tauto

theorem inf_part (x : K) :
    ∏ σ : X.Φ, Complex.normSq (σ.1 x) = ∏ w : InfinitePlace K, w x ^ w.mult := by
  refine Fintype.prod_bijective (fun σ : X.Φ => InfinitePlace.mk σ.1) ⟨fun σ σ' h => ?_, fun w => ?_⟩ _ _ fun σ => ?_
  · rcases InfinitePlace.mk_eq_iff.1 h with e | e
    · exact Subtype.ext e
    · have h1 := (X.typ σ.1).1 σ.2
      rw [conj_eq, e] at h1
      exact absurd σ'.2 h1
  · by_cases hφ : w.embedding ∈ X.Φ
    · exact ⟨⟨_, hφ⟩, InfinitePlace.mk_embedding w⟩
    · have h2 : (starRingEnd ℂ).comp w.embedding ∈ X.Φ := not_not.1 fun h => hφ ((X.typ _).2 h)
      refine ⟨⟨_, h2⟩, ?_⟩
      show InfinitePlace.mk ((starRingEnd ℂ).comp w.embedding) = w
      rw [conj_eq, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
  · have hm : (InfinitePlace.mk σ.1).mult = 2 := by
      unfold InfinitePlace.mult
      rw [if_neg (fun h => not_real X σ.1 (InfinitePlace.isReal_mk_iff.1 h))]
    rw [hm, InfinitePlace.apply, Complex.normSq_eq_norm_sq]

theorem fin_part (x : K) :
    ∏ᶠ w : FinitePlace K, w x = ∏ᶠ v : RamanujanSelberg.Pl K, ‖algebraMap K (v.adicCompletion K) x‖ := by
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_congr fun v => ?_
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  rfl

theorem prod_formula_phi {x : K} (hx : x ≠ 0) :
    (∏ σ : X.Φ, Complex.normSq (σ.1 x)) * ∏ᶠ v : RamanujanSelberg.Pl K, ‖algebraMap K (v.adicCompletion K) x‖ = 1 := by
  rw [inf_part, ← fin_part]
  exact NumberField.prod_abs_eq_one hx

end
end ArtinGaloisProofs.SlabStokes
