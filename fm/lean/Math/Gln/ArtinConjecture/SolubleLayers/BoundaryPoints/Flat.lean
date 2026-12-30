import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Boundary
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FlatBasic
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ}
  {R A : Type} [CommRing R] [CommRing A] {f : Y.𝕋 →+* R} {w : Place p}
open Polynomial hiding C

namespace Imports
variable (I : Imports Z) (s : Seq Y)
include I

theorem flat_odd (h : 𝒯.Full) (hS : 𝒯.Spans) (hJ : Y.Probes L J) (ho : Odd J.card) : (Z.flat 𝒯 s 1).raw 𝒯.S J = 0 := by
  simp only [Z.flat_raw_eq_lim_scale_mul, mul_one, fun t => (I.kuriharaNumber_eq_zero_of_odd_card h hS hJ ho (Z.crit_mem 𝒯 t)).1, mul_zero]; rfl

end Imports
end ArtinSoluble.D
