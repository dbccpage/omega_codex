import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomialHartogs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.OperatorZeta
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.SelectingPolynomial
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

theorem Ctx.Ok.eventually_exists_picks {X : Ctx W A} (ok : X.Ok) : ∀ᶠ S in high A, ∃ f : X.Ops (2 * D.b) S, X.Picks f := by
  have s : IsSeg D 0 (2 * D.b) 0 := ⟨dvd_zero _, dvd_rfl, dvd_zero _, by omega⟩
  filter_upwards [ThinPolynomials.eventually_isHighLevel ok s (ok.ribbon s), ThinPolynomials.site ok ok.ribbon s, ThinPolynomials.regAt_P (n := 2 * D.b) (b := 0) ok, ok.first] with S L h r f
  exact ThinPolynomials.exists_picks₂ L h.1 (r L h.1) f

end ArtinAllFields.EF.Rat
