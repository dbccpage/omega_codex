import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.FamilyDefs
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R]
  {A : D.Cls} {X : Set (RankInduction₂.WildPrime D.K)} {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : Rep p n R} {Y : ParallelSolutionData M n R}
open RankInduction₂ LocalAtP

variable (S A X 𝔭 P Z) in
structure Hyp : Prop extends IsZForm S (parallelLocus 0 𝔭 {} S) P Z where
  isBase : IsPBase 0 A 𝔭 X
  level : D.IsLevel A.set S
  locus : IsLocus 𝔭 {} S (parallelLocus 0 𝔭 {} S)

variable (P Y) in
structure IsMarkingDictionary : Prop where
  sl : Y.AtLim
  t : Y.t = P.t
  x : Y.x = P.r
  j : ∀ i, ∃ v, ∃ g ∈ D.k, g • (base D v).1.place = M.w i ∧ Y.j i = triangularAlgebraMul P.t (P.r g) (P.j (base D v)).y
  η : ∀ i (v : TamePrime D.K), v.1.place ∈ (Place.ofSeq p (M.q i)).prime D.F → Ideal.span (.range (P.η v)) = .span (.range (Y.η i))

end ArtinAllFields.EF.MC.ParallelDensity
