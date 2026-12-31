import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.Contragredient
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.ArchimedeanExponents
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankinSelbergFunctionalEquation₃
open ArtinGalois ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.AutomorphicParameterComparison
variable {F : Type} [Field F] [NumberField F]

theorem small_of {η : Par.Fam F} {χ : AutomorphicRepresentation.Fam F η.n} (hX : IsSameParameterFamily η χ)
    (hr : ∀ w hw, ∀ c ∈ η.re w hw, |c.2| < 1/2) (hc : ∀ w hw, ∀ c ∈ η.co w hw, |c.2.re| < 1/2) :
    CompletedLFunctionResults.Small χ := by
  obtain ⟨-, hR, hC⟩ := hX
  intro τ L U h
  rcases (InfinitePlace.mk τ).isReal_or_isComplex with hw | hw
  · obtain ⟨c, hc', e⟩ := exists_real_exponent_of_weight_ne_bot (hR τ hw) h
    rw [← e]
    exact hr _ hw c hc'
  · obtain ⟨c, hc', e⟩ := exists_complex_exponent_of_weight_ne_bot (hC τ hw) h
    rw [← e]
    split_ifs at hc' with hτ
    · exact hc _ hw c hc'
    · obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc'
      exact hc _ hw d hd

theorem core (hL : Lent) (hB : FamilyOperationsComparison) : RankinSelbergFamilyFunctionalEq := by
  intro a ε r hr F _ _ f g φ ψ η hf hg hten
  obtain ⟨h1, π, P, hπ, hP, hxP⟩ := hf
  obtain ⟨h2, π', P', hπ', hP', hxP'⟩ := hg
  have hF : AutomorphicRepresentation.FormLink := hL.ck.1.2.1
  obtain ⟨nφ, finφ, reφ, coφ, dRφ, dCφ, uφ⟩ := φ
  dsimp only at h1
  subst h1
  obtain ⟨nψ, finψ, reψ, coψ, dRψ, dCψ, uψ⟩ := ψ
  dsimp only at h2
  subst h2
  obtain ⟨h3, χ, hχ, hxχ⟩ := (hB.1 F).2.2.2 _ _ η P P' hxP hxP' hten
  obtain ⟨nη, finη, reη, coη, dRη, dCη, uη⟩ := η
  dsimp only at h3
  subst h3
  obtain ⟨n0, nT, -⟩ := (hL.xh.1 a ε r hr F).1 _ _ π π' P P' χ hπ.1 hπ'.1 hπ.2.1 hπ'.2.1 hP hP' hχ
  obtain ⟨bN, bF⟩ := hB.2.1 a ε r hr F ⟨_, finη, reη, coη, dRη, dCη, uη⟩ χ hxχ
  refine ⟨?_, fun h hre hco => ?_⟩
  · by_cases hc : ∃ t, CompletedLFunctionResults.Contra π π' t
    · obtain ⟨t, ht⟩ := hc
      exact bF ⟨{t}, (nT t ht).1⟩
    · exact bF ⟨0, (n0 fun t ht => hc ⟨t, ht⟩).1⟩
  · have hs := small_of (η := ⟨_, finη, reη, coη, dRη, dCη, uη⟩) (χ := χ) hxχ hre hco
    have h0 := no_contra hF hπ hπ' h
    obtain ⟨-, hN⟩ := n0 h0
    exact bN (hN hs)

end ArtinGaloisProofs.RankinSelbergFunctionalEquation₃

theorem ArtinGalois.ComparisonReductions.rankinSelbergFunEqReduction_holds : ArtinGalois.ComparisonReductions.RankinSelbergFunEqReduction :=
  fun _ _ hL hB => ArtinGaloisProofs.RankinSelbergFunctionalEquation₃.core hL hB
