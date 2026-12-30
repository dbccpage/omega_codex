import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LocalBaseChange.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem near_pt {y : Arc p n} (S : F.Lev) (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) [ArtinSoluble.CA.IsCNL (U c S)]
    (l : L.Pt) (Q : Sol F n (PadicAlgCl p)) (hQ : Near S y Q) (hl : ∀ v g, Q.c v g = (c v g).map l.f) :
    ∃ β : U c S →+* PadicAlgCl p, IsPt l β ∧ (uSol c S).map β = Q ∧
      ∃ f : U c S →+* Kb p, IsPowerSeriesPoint y (uSol c S) f ∧ (∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) ∧
        ∃ 𝔭 : Ideal (U c S), 𝔭.IsPrime ∧ 𝔭 ≤ RingHom.ker f ∧ 𝔭 ≤ RingHom.ker β :=
  ArtinAllFieldsProofs.SolutionAlongLocalMap.near_pt S L c hc l Q hQ hl

end ArtinAllFieldsProofs.EventuallyVersal
