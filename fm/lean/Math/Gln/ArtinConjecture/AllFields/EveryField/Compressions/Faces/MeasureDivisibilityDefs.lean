import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
variable {B R G : Type} [CommRing B] [IsCNL B] [CommRing R] [CommGroup G] [TopologicalSpace G]

def Divides (j : B →+* R) (μ μ' : MC.𝔸 B G) : Prop := j ∘ meas μ' ∈ Submodule.span R (Set.range fun ν => j ∘ meas (μ * ν))

def eulerAt (dual : Bool) (g : 𝕋 O D.K n →+* B) (T : D.K.Lev) (q : TamePrime D.K) : MC.𝔸 B T.LevelClassGroup :=
  ((uT O D.K n).Q q).eval₂ ((algebraMap B _).comp g) (Iwasawa.of _ (T.toCl (if dual then frob q.1 else (frob q.1)⁻¹)) - 1)

end ArtinAllFields.EF.Rat.CompressionFaces
