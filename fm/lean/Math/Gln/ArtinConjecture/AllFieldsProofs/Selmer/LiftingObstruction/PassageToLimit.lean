import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LayerCorrections.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

variable {E₁ : ImagQuad p} {F : Fld E₁}

theorem layer_killed {R : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] [Finite (ResidueField R)] (hp : (p : R) ∈ maximalIdeal R) (S : F.Lev)
    (P : Sol F n R) (hP : IsSol S P)
    (f : F.G → F.G → Mat n R) (w : WildPrime F → F.G → Mat n R) (e : TamePrime F → Mat n R) (ho : IsLiftObstruction S (Base.of P) f w e) (u : R)
    (h : ∀ N : ℕ, Killed S ((Base.of P).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) (Ideal.Quotient.mk _ u)
      (fun g h => (f g h).map (Ideal.Quotient.mk _)) (fun v g => (w v g).map (Ideal.Quotient.mk _))
      (fun v => (e v).map (Ideal.Quotient.mk _))) :
    Killed S (Base.of P) u f w e :=
  ArtinAllFieldsProofs.FiniteLayerSolutions.layer_main hp S P hP f w e u h

end ArtinAllFieldsProofs.SquareZeroLiftDefects
