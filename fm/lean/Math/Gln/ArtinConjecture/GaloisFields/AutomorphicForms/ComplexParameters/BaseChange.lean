import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.InfinitesimalCharacterBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesAndFrobenius
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.F8B_inf
open DworkFamily.St (Fld)

theorem conjugate_restrictEmbedding {K K' : Fld} (h : K ≤ K') (e' : K' →+* ℂ) :
    ComplexEmbedding.conjugate (ArtinGalois.Fam.rs h e') = ArtinGalois.Fam.rs h (ComplexEmbedding.conjugate e') :=
  (ComplexEmbedding.conjugate_comp e' _).symm

theorem tc {K K' : Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K] (h : K ≤ K') :
    IsTotallyComplex K' := by
  letI := ArtinGalois.alg h
  exact isTotallyComplex_of_algebra K K'

theorem part1 {K K' : Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K] (h : K ≤ K') {l : ℕ}
    (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l K K') (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) {n : ℕ}
    (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ) (hbc : ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ') (e' : K' →+* ℂ) (P : Multiset (ℤ × ℂ)) :
    ArtinGalois.Fam.HasEmbeddingParameter (ArtinGalois.Fam.rs h e') φ P ↔ ArtinGalois.Fam.HasEmbeddingParameter e' φ' P := by
  haveI := tc h
  have hK : ∀ e : K →+* ℂ, (InfinitePlace.mk e).IsComplex := fun e => IsTotallyComplex.isComplex _
  have hK' : ∀ e : K' →+* ℂ, (InfinitePlace.mk e).IsComplex := fun e => IsTotallyComplex.isComplex _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [embeddingParameter_iff₂ _ (complexParameter_rank_zero_iff φ hbc.1 hbc.2.2.1) _ (hK _), embeddingParameter_iff₂ _ (complexParameter_rank_zero_iff φ' hbc.2.1 hbc.2.2.2.1) _ (hK' _),
      parameterAtEmbedding_zero, parameterAtEmbedding_zero]
  · obtain ⟨π, π', hu, hu', hP, hP', hinf⟩ := exists_baseChange_rep_infChar h hl hc hL hn hbc
    rw [embeddingParameter_iff₂ _ hP _ (hK _), embeddingParameter_iff₂ _ hP' _ (hK' _)]
    have e1 : pE (qC π) (ArtinGalois.Fam.rs h e') = pE (qC π') e' := by
      refine eq_of (abs_re_lt_half_of_mem_pE hn π hu _) (abs_re_lt_half_of_mem_pE hn π' hu' _) ?_ ?_
      · rw [(infChar_parameterAtEmbedding π _ (hK _)).1, (infChar_parameterAtEmbedding π' e' (hK' _)).1, hinf]
      · rw [(infChar_parameterAtEmbedding π _ (hK _)).2, (infChar_parameterAtEmbedding π' e' (hK' _)).2, hinf, conjugate_restrictEmbedding]
    rw [e1]

end ArtinGaloisProofs.F8B_inf
