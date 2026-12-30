import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

open MvPowerSeries

noncomputable section

variable (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)

abbrev FormalPowerSeriesRing := MvPowerSeries (Fin g) C'

def polyradiusPow {g : ℕ} (rh : Fin g → ℝ) (I : Fin g →₀ ℕ) : ℝ := I.prod (rh · ^ ·)

def isTateSeries {C' : Type*} [NontriviallyNormedField C'] {g : ℕ} (rh : Fin g → ℝ)
    (f : MvPowerSeries (Fin g) C') : Prop :=
  MvPowerSeries.IsRestricted rh f

def polyradiusTateAlgebra (rh : Fin g → ℝ) : Subring (FormalPowerSeriesRing C' g) :=
  MvPowerSeries.IsRestricted.subring rh

def tateAlgebraEqualRadius (r : ℝ) : Subring (FormalPowerSeriesRing C' g) := polyradiusTateAlgebra C' g (fun _ => r)

def polyradiusGaussNorm {C' : Type*} [NontriviallyNormedField C'] {g : ℕ} (rh : Fin g → ℝ)
    (f : MvPowerSeries (Fin g) C') : ℝ :=
  MvPowerSeries.gaussNorm (fun a : C' => ‖a‖) rh f

def isOpenPolyradius {g : ℕ} (rh : Fin g → ℝ) : Prop := ∀ i, 0 < rh i ∧ rh i < 1

def openPolydiscFunctions : Subring (FormalPowerSeriesRing C' g) :=
  ⨅ rh : {rh : Fin g → ℝ // isOpenPolyradius rh}, polyradiusTateAlgebra C' g rh.1

def powerSeriesPartialDeriv {C' : Type*} [NontriviallyNormedField C'] {g : ℕ} (i : Fin g) :
    Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C') :=
  MvPowerSeries.pderiv (R := C') i

def vectorFieldDerivation {C' : Type*} [NontriviallyNormedField C'] {g : ℕ}
    (gc : Fin g → MvPowerSeries (Fin g) C') :
    Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C') :=
  ∑ i, gc i • powerSeriesPartialDeriv i

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
