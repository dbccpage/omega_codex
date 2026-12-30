import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunction.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

def HasNoPolarPart {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr 0 S K) (x : K) : Prop :=
  ∀ n : ℤ, n < 0 → L.co x 0 n = 0

def DiscCoordinate₃ {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr 0 S K) : K :=
  L.of fun _ i => if i = 1 then 1 else 0

def BoundedSeriesUnitCriterion : Prop := ∀ (S K : Type) [NormedField S] [NormedCommRing K] (L : Lr 0 S K) (g : K),
  HasNoPolarPart L g → ‖g‖ ≤ 1 → ‖L.co g 0 0‖ = 1 → ∃ h, HasNoPolarPart L h ∧ ‖h‖ ≤ 1 ∧ g * h = 1

def WeierstrassPreparationDegreeOne : Prop := ∀ (S K : Type) [NormedField S] [NormedCommRing K] (L : Lr 0 S K) (f : K),
  HasNoPolarPart L f → ‖f‖ ≤ 1 → ‖L.co f 0 0‖ < 1 → ‖L.co f 0 1‖ = 1 →
  ∃ (w : S) (g : K), ‖w‖ ≤ ‖L.co f 0 0‖ ∧ HasNoPolarPart L g ∧ ‖g‖ ≤ 1 ∧ f = (DiscCoordinate₃ L - L.c w) * g

end PadicSections.G.LocalCurveModels
