import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ClassFromParameter
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.FamilyFactors
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Parameters
set_option autoImplicit false
open NumberField ArtinGalois.Par
open scoped Classical

namespace ArtinGaloisProofs.e_small

theorem isReal_comp {k F : Type} [Field k] [Field F] (σ : k ≃+* F) (τ : F →+* ℂ) :
    ComplexEmbedding.IsReal (τ.comp σ.toRingHom) ↔ ComplexEmbedding.IsReal τ := by
  simp only [ComplexEmbedding.IsReal]
  constructor
  · intro h
    ext x
    have := congrArg (fun f : k →+* ℂ => f (σ.symm x)) h
    simpa using this
  · intro h
    ext x
    have := congrArg (fun f : F →+* ℂ => f (σ x)) h
    simpa using this

theorem reEq {F : Type} [Field F] {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} {τ : F →+* ℂ} (hτ : ArchimedeanWeilGroup.IsRealEmbedding τ)
    {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {φ : TotallyRealAndCMFunctoriality.Fam k} (t : k →+* ℂ)
    (ht : (InfinitePlace.mk t).IsReal) (hI : AutomorphicRepComparison.InfPar t a φ) {P : RealParameter₄} (hP : HasRealParameter₂ a P) :
    P = φ.re ⟨_, ht⟩ :=
  ArtinGaloisProofs.ParameterInductionRestriction.eq_of_class_traceReal (hτ := hτ) (ArtinGaloisProofs.ParameterInductionRestriction.class_traceReal_of_isR hP) (hI.1 ht)

theorem coEq {F : Type} [Field F] {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} {τ : F →+* ℂ} (hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ)
    {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {φ : TotallyRealAndCMFunctoriality.Fam k} (t : k →+* ℂ)
    (ht : ¬ (InfinitePlace.mk t).IsReal) (hI : AutomorphicRepComparison.InfPar t a φ) {P : ComplexParameter₅} (hP : HasComplexParameter₂ a P) :
    P = AdmissibleField.In.atEm φ t :=
  ArtinGaloisProofs.ParameterInductionRestriction.eq_of_class_traceComplex (ArtinGaloisProofs.ParameterInductionRestriction.class_traceComplex_of_isC hτ hP) (hI.2 ht)

theorem small_complex_conj {Q : ComplexParameter₅} (h : SmallC Q) : SmallC (AdmissibleField.In.cjC Q) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · simp only [AdmissibleField.In.cjC, Multiset.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact h.1 a ha
  · conv_rhs => rw [← h.2]
    simp only [AdmissibleField.In.cjC, Multiset.map_map]
    rfl

theorem smallC_atEm {k : CharactersWithLocalConditions.Fld} [NumberField k] (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ)
    (ht : ¬ (InfinitePlace.mk t).IsReal) (h : ∀ w, SmallC (φ.co w)) : SmallC (AdmissibleField.In.atEm φ t) := by
  unfold AdmissibleField.In.atEm
  rw [dif_neg ht]
  split_ifs
  · exact h _
  · exact small_complex_conj (h _)
end ArtinGaloisProofs.e_small
