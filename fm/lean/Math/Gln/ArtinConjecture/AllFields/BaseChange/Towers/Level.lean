import Gln.ArtinConjecture.AllFields.BaseChange.Towers.LevelGeneral
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n : ℕ}
  {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] [IsLocalRing R] {Th : Theory E O}

theorem centre_eq_upSeed (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) {x : Pt O (T.Tor n) R} (he : T.eis O n ≤ x.centre) (hu : T.Unr S x) :
    x.centre = upSeed h (x.pull (S.toTor T n le_rfl)).centre := Sheet.LevelChange₄.centre_unr hS h he hu

theorem exists_raise (P : Th.ComplexesTheorems) (hS : S.Large) (hT : T.Large) (h : S ≤ T) {x : Pt O (S.Tor (n + 1)) R} (hx : Th.IsPointOfSheet x)
    (hs : T.IsSeedPt (upSeed h x.centre)) :
    ∃ x' : Pt O (T.Tor (n + 1)) R, Th.IsPointOfSheet x' ∧ T.Unr S x' ∧ x'.pull (S.toTor T _ le_rfl) = x ∧ x'.centre = upSeed h x.centre ∧ Th.Lowers x' x := by
  obtain ⟨B, X, _, _, _, _, y, π, z, U⟩ := Sheet.LevelChange₄.exists_univ (P.upTo hS) (P.upTo hT) h hx.near.seed hs
  obtain ⟨x, r, rfl⟩ := Sheet.LevelChange₄.exists_isRaise U.PS U.PT h hx hs
  have nr := r.near U.PS h hs
  have L := U.lowers (U.on_and_hecke_eq_of_univ P) nr r.unr rfl
  exact ⟨x, L.on_iff.2 ⟨hx, r.roots⟩, r.unr, rfl, Sheet.LevelChange₄.centre_unr U.PS.hasSplitArtinAndInjectiveUnits₂ h nr.seed.eis_le r.unr, L⟩

theorem levels (P : Th.ComplexesTheorems) : Th.Levels := by
  rintro F S T hS hT h n R _ _ x hx hu _ rfl h₀
  obtain ⟨B, X, _, _, _, _, y, π, z, U⟩ := Sheet.LevelChange₄.exists_univ (P.upTo hS) (P.upTo hT) h (𝔰 := (Sheet.LevelChange₄.dn S x).centre) h₀.seed
    (Sheet.LevelChange₄.centre_unr (P.hypU hS) h hx.seed.eis_le hu ▸ hx.seed)
  exact U.lowers (U.on_and_hecke_eq_of_univ P) hx hu rfl

end ArtinAllFields.BaseChange₃
