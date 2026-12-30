import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.UniversalDeformation.FixedComponents
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem univ (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) (h : solIdeal c S ≠ ⊤) :
    ArtinSoluble.CA.IsCNL (U c S) ∧ (∀ u : U c S, ∃ a : L, ¬ IsUnit (u - algebraMap L (U c S) a)) ∧
      ∀ 𝔮 : Ideal (U c S), 𝔮 ≠ ⊤ → IsSol S ((uSol c S).map (Ideal.Quotient.mk 𝔮)) := by
  obtain ⟨o⟩ := ArtinAllFieldsProofs.ClosedConditionRepresentability.exists_pt L c S h
  obtain ⟨cnl, hu⟩ := (ArtinAllFieldsProofs.ClosedConditionRepresentability.prob L c S).universal o
  have cnl' : ArtinSoluble.CA.IsCNL (U c S) := cnl
  have hu' : IsSol S (uSol c S) := hu
  refine ⟨cnl', fun u => ?_, fun 𝔮 h𝔮 => ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨Ser.const L r, fun hu2 => Ser.sub_const_mem_max (O := L) r ?_⟩
    have : IsLocalHom (Ideal.Quotient.mk (solIdeal c S)) :=
      Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
    refine (isUnit_map_iff (Ideal.Quotient.mk (solIdeal c S)) _).1 ?_
    rw [map_sub]
    exact hu2
  · have : Fact (𝔮 ≠ ⊤) := ⟨h𝔮⟩
    have : IsLocalRing (U c S ⧸ 𝔮) := ArtinAllFields.EF.RankInduction₂.Rep.localQuot
    have : IsLocalHom (Ideal.Quotient.mk 𝔮) := ArtinAllFields.EF.RankInduction₂.Rep.localMk
    exact ArtinAllFieldsProofs.ClosedConditionRepresentability.isSol_map (Ideal.Quotient.mk 𝔮) hu'

end ArtinAllFieldsProofs.EventuallyVersal
