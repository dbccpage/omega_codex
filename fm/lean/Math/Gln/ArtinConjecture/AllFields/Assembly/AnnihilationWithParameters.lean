import Gln.ArtinConjecture.AllFields.Assembly.Support.Defs
namespace ArtinAllFields.Top
open CategoryTheory ArtinSoluble CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {O Γ B : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] (Pa : Patched E O) (δ : S.Tor N →ₜ* Γ) (o : ArtinAllFields.Pt O Γ B)

def KilledAt {A : Type} (t : Top.Terms S A) (c : A → B) (k : ℤ) : Prop := ∃ (Y : OperatorCalculus.Cx B) (L : OperatorCalculus.Lift o ((Pa.ch δ).Y .univ) Y),
  OperatorCalculus.RankAt (.id B) (t.eval (fun r => algebraMap B (End Y) (c r)) fun w i => L.map ((Pa.ch δ).hecke .univ w i) : End Y) (-k) 0

end ArtinAllFields.Top
