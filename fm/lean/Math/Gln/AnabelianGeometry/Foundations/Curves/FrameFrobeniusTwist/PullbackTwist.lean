import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.LevelStatements
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FunctionFields

noncomputable section

open Classical

namespace PadicSections.G.PullbackTransport

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.KummerTwistStatements PadicSections.G.FixedFieldEquivRestriction PadicSections.G.DivisorClassMap PadicSections.G.DivisorTransportEquiv
  PadicSections.G.ValuationComapEquiv

theorem valuation_comap_zpow_eq_iff {F F' : Type} [Field F] [Field F'] (e : F ≃+* F') (A : ValuationSubring F) (x y : F')
    (m n : ℤ) :
    (A.comap e.symm.toRingHom).valuation x ^ m = (A.comap e.symm.toRingHom).valuation y ^ n ↔
      A.valuation (e.symm x) ^ m = A.valuation (e.symm y) ^ n := by
  rw [← map_zpow₀, ← map_zpow₀, veq, map_zpow₀, map_zpow₀, map_zpow₀, map_zpow₀]

theorem pu_dm_dm {k F E F' E' : Type} [Field k] [Field F] [Field E] [Field F'] [Field E']
    [Algebra k F] [Algebra k E] [Algebra k F'] [Algebra k E'] (a : F →ₐ[k] E) (a' : F' →ₐ[k] E')
    (e₁ : F ≃+* F') (σ₁ : k ≃+* k) (he₁ : ∀ c, e₁ (algebraMap k F c) = algebraMap k F' (σ₁ c))
    (e₂ : E ≃+* E') (σ₂ : k ≃+* k) (he₂ : ∀ c, e₂ (algebraMap k E c) = algebraMap k E' (σ₂ c))
    (hc : ∀ x, a' (e₁ x) = e₂ (a x)) (D : PadicSections.B.HDiv k F) (D' : PadicSections.B.HDiv k E) (h : ZarhinThetaJacobians.IsDivisorPullback₂ a D D') :
    ZarhinThetaJacobians.IsDivisorPullback₂ a' (dm e₁ σ₁ he₁ D) (dm e₂ σ₂ he₂ D') := by
  intro W' V' t' u' hWV ht hu
  obtain ⟨W, rfl⟩ := (hq e₂ σ₂ he₂).surjective W'
  obtain ⟨V, rfl⟩ := (hq e₁ σ₁ he₁).surjective V'
  obtain ⟨t, rfl⟩ := e₁.surjective t'
  obtain ⟨u, rfl⟩ := e₂.surjective u'
  rw [← unif_iff] at ht hu
  have hWV' : W.1.comap a.toRingHom = V.1 := by
    ext x
    have h1 := congrArg (fun A : ValuationSubring F' => e₁ x ∈ A) hWV
    simp only [hq_val_eq_comap, ValuationSubring.mem_comap] at h1
    simp only [ValuationSubring.mem_comap]
    simpa [hc] using h1
  rw [divisorMap_apply, divisorMap_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hq_val_eq_comap, valuation_comap_zpow_eq_iff, hc]
  simpa using h W V t u hWV' ht hu

theorem pullback_twist_of_hypotheses (hPuE : ZarhinThetaJacobians.PuE) (hPuP : PuP) : PuT := by
  intro p _ K k _ _ _ _ _ hac 𝒯 N Z hle hle' hZ hFo D
  have hZ' : B.IsFunField k (subfieldInTwist 𝒯 p Z) :=
    (PadicSections.G.FunctionFieldTransport.isFun_iff (eZ 𝒯 p Z) _ (heZ 𝒯 p Z)).1 hZ
  have heL' := PadicSections.G.DivisorTransportEquiv.he_symm _ _ (heL 𝒯 p N)
  have hFt : B.IsFunField k (fx k (𝒯.twL p).ρ N) :=
    (PadicSections.G.FunctionFieldTransport.isFun_iff (eL 𝒯 p N).symm _ heL').1 hFo
  obtain ⟨E, hE⟩ := hPuE k Z (fx k 𝒯.ρ N) hZ hFo (IntermediateField.inclusion hle) D
  have h1 := (hPuP k Z (fx k 𝒯.ρ N) (fx k 𝒯.ρ N) hac hZ hFo hFo (IntermediateField.inclusion hle)
    (AlgHom.id k _)).1 D E hE
  have hE' := pu_dm_dm (IntermediateField.inclusion hle) (IntermediateField.inclusion hle')
    (eZ 𝒯 p Z) _ (heZ 𝒯 p Z) (eL 𝒯 p N).symm _ heL' (fun x => rfl) D E hE
  have h2 := (hPuP k (subfieldInTwist 𝒯 p Z) (fx k (𝒯.twL p).ρ N) (fx k (𝒯.twL p).ρ N) hac hZ' hFt hFt
    (IntermediateField.inclusion hle') (AlgHom.id k _)).1 _ _ hE'
  rw [picardMap_mk, h2, h1, picardMap_mk]

end PadicSections.G.PullbackTransport
