import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePoints.Main
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}

theorem Roots.exists_bases (r : Roots O A) : ∃ B : Bases O A, B.toRoots = r := BasePoints₂.exists_bases r

theorem Bases.exists_chain (B : Bases O A) : ∃ 𝔜, B.Under 𝔜 := JetLifting.exists_chain B

end ArtinAllFields.EF.LocalAtP
