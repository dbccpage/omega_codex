import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Masses.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}

theorem nuOrd (H : Hyp Th n) (laws : Laws Th n) (hA : PartA Th (n + 1)) (m : ℕ) : NuOrd n Th m := by
  induction m with
  | zero => intro F A S σ γ j f _ _; simp [Site.Ord]
  | succ m ih => exact MassSymbols.succ ⟨H, .inr ⟨rfl, laws⟩, hA, ih⟩

end ArtinAllFields.EisensteinLadder
