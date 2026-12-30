import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtin.FinitePlaces
import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtin.InfinitePlaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.StrongArtinFromAutomorphy
open ArchimedeanWeilGroup ArchimedeanWeilGroup.GaloisRepInfinitePlaces ArchimedeanWeilGroup.WeilToGaloisMap
open DworkFamily.St (Qb Fld AbsGaloisRat)

theorem inf_gal {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) {N : ℕ}
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin N) ℂ)
    (j : AlgebraicClosure F ≃+* CharactersWithLocalConditions.Qb) (ρ : CharactersWithLocalConditions.Gal k →* Matrix (Fin N) (Fin N) ℂ) (hG : WeilDeligneDictionary.IsGaloisRepTransport σ j r ρ)
    (Are : ∀ w : InfinitePlace k, w.IsReal → ArtinGalois.Par.RealParameter₄) (Aco : ∀ w : InfinitePlace k, w.IsComplex → ArtinGalois.Par.ComplexParameter₅)
    (hre : ∀ (w : InfinitePlace k) (hw : w.IsReal) (c : AbsGaloisRat) (i : Qb →+* ℂ), c ∈ DworkFamily.St.Gal k →
      (∀ z, i (c z) = star (i z)) → w = InfinitePlace.mk (i.comp (algebraMap k Qb)) →
      Are w hw = (rq ρ c).val.charpoly.roots.map fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ)))
    (hco : ∀ w hw, Aco w hw = Multiset.replicate N ((0 : ℤ), (0 : ℂ)))
    (ψ : ∀ t : k →+* ℂ, Representation ℂ (ArchimedeanLanglandsParameter.W t) (Fin N → ℂ))
    (hR : ∀ t hw, ArtinGalois.Par.HasRealParameter₂ (ψ t) (Are (InfinitePlace.mk t) hw))
    (hC : ∀ t hw, ArtinGalois.Par.HasComplexParameter₂ (ψ t) (if t = (InfinitePlace.mk t).embedding then Aco (InfinitePlace.mk t) hw
      else (Aco (InfinitePlace.mk t) hw).map fun c => (-c.1, c.2)))
    (φ : TotallyRealAndCMFunctoriality.Fam k) (hk : ∀ t, AutomorphicRepComparison.InfPar t (ψ t) φ)
    (θ : AlgebraicClosure F →+* ℂ) (b : Representation ℂ (ArchimedeanLanglandsParameter.W (θ.comp (algebraMap F _))) (Fin N → ℂ))
    (hb : AutomorphicRepComparison.InfPar ((θ.comp (algebraMap F _)).comp σ.toRingHom) b φ) :
    ∃ X : GL (Fin N) ℂ, ∀ (w : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap F _))) g,
      (∀ y, (θ (g y) : Quaternion ℝ) * w.1.val = w.1.val * θ y) → ∀ z, b w (X.val *ᵥ z) = X.val *ᵥ (r g).val *ᵥ z := by
  obtain ⟨d, hd, -⟩ := exD θ
  let τ : F →+* ℂ := θ.comp (algebraMap F _)
  let t : k →+* ℂ := τ.comp σ.toRingHom
  let up : ArchimedeanLanglandsParameter.W τ → ArchimedeanLanglandsParameter.W t := fun x => ⟨x.1, (W_comp σ τ).symm ▸ x.2⟩
  have key : Nonempty ((rp d r).Equiv b) := by
    by_cases hr : IsRealEmbedding τ
    · have hm := (re_iff σ τ).2 hr
      obtain ⟨c, hc⟩ := conj_ex θ hr
      have hs : ∀ a : k, j.symm (a : CharactersWithLocalConditions.Qb) = algebraMap F _ (σ a) := fun a => by rw [← hG.1 a, j.symm_apply_apply]
      let g : CharactersWithLocalConditions.G := ((j.symm.trans c.toRingEquiv).trans j).toRatAlgEquiv
      have ga : ∀ z, g z = j (c (j.symm z)) := fun z => rfl
      have hg : g ∈ CharactersWithLocalConditions.Gal k := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
        rw [ga, show x = ((⟨x, hx⟩ : k) : CharactersWithLocalConditions.Qb) from rfl, hs, c.commutes, hG.1]
      have hgc : ρ ⟨g, hg⟩ = (r c).val := hG.2 _ c fun z => by
        show j (c z) = g (j z)
        rw [ga, j.symm_apply_apply]
      have hcc : c * c = 1 := AlgEquiv.ext fun y => θ.injective (by
        show θ (c (c y)) = θ y
        rw [hc, hc, Complex.conj_conj])
      have hsq : ρ ⟨g, hg⟩ * ρ ⟨g, hg⟩ = 1 := by
        rw [hgc, ← Units.val_mul, ← map_mul, hcc, map_one, Units.val_one]
      have hA := hre _ hm g (θ.comp j.symm.toRingHom) hg (fun z => by
        show θ (j.symm (g z)) = star (θ (j.symm z))
        rw [ga, j.symm_apply_apply, hc]
        rfl) (congrArg InfinitePlace.mk (RingHom.ext fun a => (congrArg θ (hs a)).symm))
      rw [show (rq ρ g).val = ρ ⟨g, hg⟩ from val_extended_rep_eq ρ ⟨g, hg⟩] at hA
      have hT := trace_real_parameter _ hsq (hA ▸ hR t hm)
      refine ArchimedeanWeilGroup.w2 _ τ _ (rp d r) _ b _ (cls0 θ d hd r _ (fun x hx => ?_) fun x hx => ?_) (hb.1 hm)
      · rw [← (hT (up x)).1 hx]
        exact ((hk t).1 hm).2 (up x)
      · rw [rel_uniq θ (hd x) (rel_conj_of_inJ θ hx hc), ← hgc, ← (hT (up x)).2 hx]
        exact ((hk t).1 hm).2 (up x)
    · have hm : ¬ (InfinitePlace.mk t).IsReal := fun e => hr ((re_iff σ τ).1 e)
      have hA := hC t (InfinitePlace.not_isReal_iff_isComplex.1 hm)
      rw [hco, Multiset.map_replicate] at hA
      simp only [neg_zero, ite_self] at hA
      refine ArchimedeanWeilGroup.w2 _ τ _ (rp d r) _ b _ (cls0 θ d hd r _ (fun x hx => ?_) fun x hx => ?_) (hb.2 hm)
      · rw [← trace_complex_parameter hA (up x) hx]
        exact ((hk t).2 hm).2 (up x)
      · exact (WeilGroupStructure.not_both (WeilGroupStructure.inC_of_not_isRealEmbedding hr x) hx).elim
  obtain ⟨e⟩ := key
  obtain ⟨X, hX⟩ := ofEquiv _ _ e
  refine ⟨X, fun w g hg z => ?_⟩
  have : g = d w := rel_uniq θ hg (hd w)
  rw [hX, this]
  rfl

end ArtinGaloisProofs.StrongArtinFromAutomorphy
end
