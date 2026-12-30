import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.FactorsAtInfinity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Complex ArtinSoluble ArtinSoluble.Z ArtinGalois ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂
variable {π : Form}

theorem out_mem (q : GQ ⧸ π.G) (g : GQ) (h : (g : GQ ⧸ π.G) = q) : emb π q.out = emb π g := by
  refine emb_eq.2 ?_
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  exact h.symm

def placeEquiv {Φ : Set GQ} (hty : IsType π.G Φ) :
    {q : GQ ⧸ π.G // q.out ∈ Φ} ≃ InfinitePlace π.K :=
  Equiv.ofBijective (fun q => InfinitePlace.mk (emb π q.1.out)) ⟨fun a b h => by
    rcases InfinitePlace.mk_eq_iff.1 h with h | h
    · refine Subtype.ext ?_
      have := emb_eq.1 h
      rwa [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    · exfalso
      rw [← emb_conj] at h
      have h1 := hty.2 _ b.2 _ (π.G.inv_mem (emb_eq.1 h))
      exact (hty.1 _).1 a.2 (by simpa [mul_assoc] using h1),
    fun w => by
      obtain ⟨g, hg⟩ := emb_surj (π := π) w.embedding
      by_cases hgΦ : g ∈ Φ
      · have ho : (g : GQ ⧸ π.G).out ∈ Φ := by
          have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : GQ ⧸ π.G)).symm
          simpa using hty.2 g hgΦ _ this
        exact ⟨⟨_, ho⟩, by dsimp only; rw [out_mem _ g rfl, hg, InfinitePlace.mk_embedding]⟩
      · have hc : Qb.conj * g ∈ Φ := by
          by_contra h; exact hgΦ ((hty.1 g).2 h)
        have ho : ((Qb.conj * g : GQ) : GQ ⧸ π.G).out ∈ Φ := by
          have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((Qb.conj * g : GQ) : GQ ⧸ π.G)).symm
          have h2 := hty.2 _ hc _ this
          rwa [← mul_assoc, mul_inv_cancel, one_mul] at h2
        exact ⟨⟨_, ho⟩, by dsimp only; rw [out_mem _ _ rfl, emb_conj, hg, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]⟩⟩

variable {r : LocalCorrespondence.Rec} {ρ : AutomorphicRepresentation.Rep π.K π.f.n} {φ χ : AutomorphicRepresentation.Fam π.K π.f.n} {Φ : Set GQ}

theorem complex_place (hT : IsOverTotallyComplexField π) (w : InfinitePlace π.K) : ¬ w.IsReal := by
  obtain ⟨g, hg⟩ := emb_surj (π := π) w.embedding
  rw [InfinitePlace.isReal_iff, ← hg]
  exact not_real hT g

theorem gamInf_eq (hR : IsRepOf r π ρ φ) (hχ : ∀ τ, Nonempty ((χ.inf τ).Equiv (φ.inf τ).dual))
    (hΦ : π.Critical Φ) (hty : IsType π.G Φ) (hT : IsOverTotallyComplexField π) (ε : LocalCorrespondence.EpsilonFactorFunction) (A : CompletedLFunctionResults.Aux π.K) (hc : A.c = 1) (s : ℂ) :
    gamInf π Φ s = (∏ w, CompletedLFunctionResults.epsAt ε A φ (.inr w) (s + π.x)) * CompletedLFunctionResults.InfiniteLFactorInv A φ (s + π.x) /
      CompletedLFunctionResults.InfiniteLFactorInv A χ (1 - (s + π.x)) := by
  rw [gamInf, ← finprod_subtype_eq_finprod_cond (fun q : GQ ⧸ π.G => q.out ∈ Φ),
    ← finprod_comp_equiv (placeEquiv hty).symm, finprod_eq_prod_of_fintype, CompletedLFunctionResults.InfiniteLFactorInv, CompletedLFunctionResults.InfiniteLFactorInv,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain ⟨q, rfl⟩ := (placeEquiv hty).surjective w
  rw [Equiv.symm_apply_apply]
  have hτ : A.t (placeEquiv hty q) = emb π q.1.out ∨ A.t (placeEquiv hty q) = ComplexEmbedding.conjugate (emb π q.1.out) := by
    rcases InfinitePlace.mk_eq_iff.1 (A.pl (placeEquiv hty q)) with h | h
    · exact .inl h
    · exact .inr (by rw [← h]; exact (star_star _).symm)
  obtain ⟨h1, h2, h3⟩ := place_factors hR hχ hΦ hty hT _ q.2 _ hτ
  have hr : (placeEquiv hty q).IsReal = False := eq_false (complex_place hT _)
  simp only [CompletedLFunctionResults.epsAt, CompletedLFunctionResults.InverseLocalLFactor₂, hr, hc, Units.val_one, map_one]
  rw [h1, h2, h3, epsilonOfWeights, invGammaFactorProd, invDualGammaFactorProd]
  simp only [div_eq_mul_inv, ← Finset.prod_inv_distrib, Finset.prod_mul_distrib, inv_inv]
  ring

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂
