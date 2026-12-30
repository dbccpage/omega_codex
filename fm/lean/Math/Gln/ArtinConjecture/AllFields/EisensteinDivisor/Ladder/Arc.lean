import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ArcDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Lift
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Arc.Law
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Arc.Flag
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Arc.InitialPoint
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}
  (H : Hyp Th n) {σ : Site Th n A S} (a : σ.Arc)

theorem exists_flat (t : Fin (n + 1) → R) {s : R} (h : t (.last n) = s) :
    ∃ φ : Ot t →ₐ[R] Cone (n + 1) s, ∀ y, (φ (Ot.of t y)).m = flat t y := ArcFlags.flat_hom t h

include H

variable (σ) in
theorem Site.nonempty_arc : Nonempty σ.Arc := ArcFlags.nonempty H σ

namespace Site.Arc
theorem dvd_iff {f} : PowerSeries.X ^ m ∣ a.arc f ↔ σ.t ^ m ∣ f := ArcFlags.dvd_iff H a
theorem coeff_eq {f} (h : σ.t ^ m ∣ f) : PowerSeries.coeff m (a.arc f) = a.ι (σ.Γ.lead m f) := ArcFlags.coeff_eq H a h
theorem isArc (h : CycAt Th σ.Γ.x (σ.t ^ m)) : IsArc a.x a.T m := ArcFlags.isArc H a h

theorem law (h : CycAt Th σ.Γ.x (σ.t ^ 2))
    (hΦ : ∀ g h g' h' : Option (Levi (n + 1)) → F.G,
      PowerSeries.coeff 1 (gram a.T g h) * e0 a.x g' h' = PowerSeries.coeff 1 (gram a.T g' h') * e0 a.x g h) :
    σ.Γ.ContinuationLaw ∧ ∃ r, LiftsBy a.x a.T 2 r := ArcFlags.law H a h hΦ

theorem galAt (h : ∀ m, CycAt Th σ.Γ.x (σ.t ^ m)) (h2 : ∃ r, LiftsBy a.x a.T 2 r)
    (hG : ∀ g h : Option (Full (n + 1)) → F.G, gram a.T g h = 0) : GalAt Th σ.Γ.x.centre := ArcFlags.galAt H a h h2 hG
end Site.Arc

variable (σ) in
theorem Site.exists_sd : ∃ z : Sd F O (n + 1), z.IsAt S ∧ z.InCharts ∧ z.pt S = σ.Γ.x.centre ∧
    ∀ V, S ≤ V → z.IsAt V → ∃ τ : Site Th n A V, τ.Γ.x.centre ≤ z.pt V := ArcFlags.exists_sd σ H

end ArtinAllFields.EisensteinLadder
