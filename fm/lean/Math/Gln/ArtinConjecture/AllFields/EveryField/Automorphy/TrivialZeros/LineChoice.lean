import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.GenericUnit
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}
  (ok : Ok C k) (σ : Site k u) (P : Pt S N B)

theorem not_root {a : CommonLineData N σ} {τ : Line k S} {j y z'} (U : IsUnobstructed₃ (𝔜.pt 0 (2 * D.b + 2 * D.b + 1)) S) (via : a.Via P) (on : a.MatchesLineData τ) (ap : Apart (E := N.E) (frob P.v) z')
    (l : Linked (E := N.E) 𝔜 S u j y (P.z.comp (toK O D Empty _)) z') :
    ¬ IsRoot (E := N.E) τ.q ((z'.comp (subSolutionHom O D _ D.N (2 * D.b))).comp (plainDataHom O D _)) a.α := RetractionPrimitivity.not_second via on U ap l

include ok
theorem frequently_via : ∃ᶠ a in σ.aims S N, a.Via P := RetractionPrimitivity.often_via σ P

theorem fits (r) : ∀ᶠ a in σ.aims S N, a.Via P → ∀ τ, a.MatchesLineData τ → a.Fits P τ r := (RetractionPrimitivity.eventually_fits σ P).mono fun _ h => h r

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
