import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.SimpleEigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.HeckeRingRegularity
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

theorem IsHighLevel.exists_free (L : IsHighLevel X n b S) (s : Site X b S (X.B.P 0 n b S)) (r : RegAt (RankInduction₂.hecke (X.Y n b S)) ((overK (X.B.P 0 n b S)).comap (plainDataHom (OO W) D n)))
    (pos : 0 < m) : ∃ a : X.OperatorForm n S, X.Free b m a := by
  obtain ⟨f, -, h, -⟩ := exists_simple L L pos s s
  obtain ⟨Q, t⟩ := h.hecke _ (s.prime.comap _) s.reg.le le_rfl r
  obtain ⟨a, h⟩ := exists_form L pos s (t.isThin L)
  exact ⟨a, _, h, fun T => by rw [coeff_mp]; exact frameFree_dataP _⟩

end ArtinAllFields.EF.Rat.ThinPolynomials
