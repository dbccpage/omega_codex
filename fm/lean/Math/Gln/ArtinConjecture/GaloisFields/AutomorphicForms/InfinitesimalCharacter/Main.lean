import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InfinitesimalCharacter.RealPlaceParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InfinitesimalCharacter.RankZero
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.StepFromParameters
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.InfinitesimalCharacterParameters

theorem pos_case (F : Type) [Field F] [NumberField F] (n : ℕ) (hn : 0 < n) (φ : RamanujanSelberg.G F n → ℂ)
    (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) :
    (∀ (w : InfinitePlace F) (hw : w.IsReal) P, ArtinGalois.Aut.HasRealLocalParameter w hw φ P → ∀ τ : F →+* ℂ, InfinitePlace.mk τ = w →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.HasInfinitesimalCharacter τ ψ (AutomorphicRepresentationsGL.pz (AutomorphicRepresentationsGL.restrictRealParameterToComplex P))) ∧
    ∀ (w : InfinitePlace F) (hw : w.IsComplex) P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.HasInfinitesimalCharacter w.embedding ψ (AutomorphicRepresentationsGL.pz P) ∧
        RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.embedding) ψ (AutomorphicRepresentationsGL.antiholomorphicExponents P) := by
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  obtain ⟨π, -, hR⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds F n e hn hE).1 φ hc hs
  obtain ⟨ψ, hψ, h0, -⟩ := RamanujanSelberg.upV F n π
  have hχ : (fun g => ψ (e g)) ∈ ArtinGalois.Aut.SatakeSpan φ := hR.2 ψ hψ
  have hχ0 : (fun g => ψ (e g)) ≠ 0 := fun h => h0 (funext fun x => by
    simpa using congrFun h (e.symm x))
  have hI : ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ (fun g => ψ (e g)) (π.inf τ) := fun τ =>
    (RamanujanSelberg.infE RamanujanSelberg.isoB F n e ψ τ _ hE).2 (RamanujanSelberg.fin_inf F n π ψ hψ τ)
  constructor
  · intro w hw P hP τ hτ
    rw [parR_to e hE hR.1 w hw P hP]
    subst hτ
    refine ⟨_, hχ, hχ0, ?_⟩
    have h1 := hI τ
    unfold AutomorphicRepresentationsGL.Cusp.inf at h1
    rwa [dif_pos hw] at h1
  · intro w hw P hP
    rw [ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e hE hR.1 w hw P hP]
    have hne : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun he =>
      InfinitePlace.not_isReal_iff_isComplex.2 hw (InfinitePlace.isReal_iff.2 he)
    have hmk : InfinitePlace.mk (ComplexEmbedding.conjugate w.embedding) = w := by
      rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
    refine ⟨_, hχ, hχ0, ?_, ?_⟩
    · have h1 := hI w.embedding
      rwa [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_emb π w hw _ (InfinitePlace.mk_embedding w) rfl] at h1
    · have h2 := hI (ComplexEmbedding.conjugate w.embedding)
      rwa [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_conj π w hw _ hmk hne] at h2

theorem zero_case (F : Type) [Field F] [NumberField F] (φ : RamanujanSelberg.G F 0 → ℂ)
    (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) :
    (∀ (w : InfinitePlace F) (hw : w.IsReal) P, ArtinGalois.Aut.HasRealLocalParameter w hw φ P → ∀ τ : F →+* ℂ, InfinitePlace.mk τ = w →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.HasInfinitesimalCharacter τ ψ (AutomorphicRepresentationsGL.pz (AutomorphicRepresentationsGL.restrictRealParameterToComplex P))) ∧
    ∀ (w : InfinitePlace F) (hw : w.IsComplex) P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.HasInfinitesimalCharacter w.embedding ψ (AutomorphicRepresentationsGL.pz P) ∧
        RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.embedding) ψ (AutomorphicRepresentationsGL.antiholomorphicExponents P) := by
  constructor
  · intro w hw P hP τ _
    rw [realParameter_eq_zero_rank_zero w hw φ P hP]
    refine ⟨φ, self_mem_span_rank_zero φ hc hs, hc.ne, ?_⟩
    simpa [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.restrictRealParameterToComplex] using infinitesimalCharacter_rank_zero τ φ
  · intro w hw P hP
    rw [complexParameter_eq_zero_rank_zero w hw φ P hP]
    refine ⟨φ, self_mem_span_rank_zero φ hc hs, hc.ne, ?_, ?_⟩
    · simpa [AutomorphicRepresentationsGL.pz] using infinitesimalCharacter_rank_zero w.embedding φ
    · simpa [AutomorphicRepresentationsGL.antiholomorphicExponents] using infinitesimalCharacter_rank_zero (ComplexEmbedding.conjugate w.embedding) φ

end ArtinGaloisProofs.InfinitesimalCharacterParameters

theorem ArtinGalois.TopN2.nInfPar_holds : ArtinGalois.TopN2.NInfPar := by
  unfold ArtinGalois.TopN2.NInfPar ArtinGalois.TopN2.InfPar'
  intro _ F _ _ n φ hc hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ArtinGaloisProofs.InfinitesimalCharacterParameters.zero_case F φ hc hs
  · exact ArtinGaloisProofs.InfinitesimalCharacterParameters.pos_case F n hn φ hc hs
