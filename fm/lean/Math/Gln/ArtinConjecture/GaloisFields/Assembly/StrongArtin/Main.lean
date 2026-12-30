import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtin.ArchimedeanConditions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StrongArtinFromAutomorphy

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem transfer (hL2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (A : ArtinGalois.Par.Fam k) (hpos : 0 < A.n)
    (ρr : Gal(AlgebraicClosure F/F) →* GL (Fin A.n) ℂ) (j : AlgebraicClosure F ≃+* CharactersWithLocalConditions.Qb)
    (ρ : CharactersWithLocalConditions.Gal k →* Matrix (Fin A.n) (Fin A.n) ℂ) (hG : WeilDeligneDictionary.IsGaloisRepTransport σ j ρr ρ) (hc : Continuous ρ)
    (E : CharactersWithLocalConditions.Fld) (hf : FiniteDimensional ℚ E) (hE : ∀ g : CharactersWithLocalConditions.Gal k, (g : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal E → ρ g = 1)
    (hO : ArtinGalois.Par.OfArtin k (rq ρ) A) {m : ℕ} (h : m = A.n) (π : AutomorphicRepresentation.Rep k m) (ψ : AutomorphicRepresentation.Fam k m)
    (hcu : π.Cuspidal) (hun : π.Unitary) (hrec : π.Rec r ψ) (hX : ArtinGalois.Par.IsSameParameterFamily A (h ▸ ψ)) :
    ∃ (π : AutomorphicRepresentation.Rep F A.n) (φ : AutomorphicRepresentation.Fam F A.n), π.Cuspidal ∧ π.Unitary ∧ π.Rec r φ ∧ φ.Gal ρr := by
  subst h
  obtain ⟨π', l⟩ := (hL2.liftC a ε r hL k k (RingEquiv.refl k) A.n).1 π hcu
  obtain ⟨ρF, l'⟩ := (hL2.liftC a ε r hL k F σ A.n).2 hpos π'
  obtain ⟨ψF, hF⟩ := l'.ex
  have hk := (l.rc ψ).1 hrec
  refine ⟨ρF, ψF, l'.cusp, l'.uni.2 (l.uni.1 hun), (l'.rc ψF).2 hF, fun v ι hι => ?_, fun θ => ?_⟩
  · have key := fin_key ρ E hf hE A.fin hO.2.1 ψ.fin hX.1 (AutomorphicRepComparison.famC π').fin hk.1 (AutomorphicRepresentationsGL.plE σ v)
    have hv := hF.1 v
    rw [key] at hv
    exact hL2.auxiliaryHypotheses₃.df.gal k F σ A.n ρr j ρ v (ψF.fin v) (wd ρ E hf hE _) hG hc rfl
      (fun w g e => congrArg ρ (Subtype.ext e.symm)) hv ι hι
  · exact inf_gal σ ρr j ρ hG A.re A.co hO.2.2.1 hO.2.2.2 ψ.inf hX.2.1 hX.2.2 (AutomorphicRepComparison.famC π') (fun t => hk.2 t) θ _
      (hF.2 (θ.comp (algebraMap F _)))

end ArtinGaloisProofs.StrongArtinFromAutomorphy

theorem ArtinGalois.ComparisonReductions.strong_artin_reduction_holds : ArtinGalois.ComparisonReductions.StrongArtinTransferOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.StrongArtinTransferOfLocalGlobal
  intro hL2 _ _ a ε r hL F _ _ k _ e d hSA N ρr hcont hpos hirr hN
  obtain ⟨j, ρ, hG, hc, ⟨E, hnf, -, hE⟩, -, -, hI, -⟩ := hL2.auxiliaryHypotheses₃.df.galEx k F e.symm N ρr hcont
  obtain ⟨f, -, hArt⟩ := hSA N (ArtinGaloisProofs.StrongArtinFromAutomorphy.rq ρ) hN (ArtinGaloisProofs.StrongArtinFromAutomorphy.artinRep_rq₂ ρ hc) (ArtinGaloisProofs.StrongArtinFromAutomorphy.artinIrr_rq₂ ρ (hI hpos hirr))
  obtain ⟨A, hO, h, π, ψ, ⟨hcu, hun, -⟩, hrec, hX⟩ := hArt a ε r hL
  obtain rfl : A.n = N := hO.1
  exact ArtinGaloisProofs.StrongArtinFromAutomorphy.transfer hL2 hL e.symm A hpos ρr j ρ hG hc E hnf.to_finiteDimensional (fun g hg => (hE g).1 hg) hO h π ψ hcu hun hrec hX

end
