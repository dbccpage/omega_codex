import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumIndependence
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.SeparatingRootCounts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

def DegreeOneTraceLinearIndependence : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (S₀ : Finset (Pl F)) (S : Finset (Pl L)) (a : ShiftedCuspidalTerm S →₀ ℂ) (e : Pl L → ℂ),
  ProductsExactOff S₀ → Over S₀ S → StAt S₀ S → (∀ u ∉ S, HasResidueDegreeOne F u → (a.sum fun x c => c * fn x.1 (u, 1)) = 0) → satakeSystemTheory.Cusp S (ch e) → ∀ P ∉ S₀, ∀ i : ℕ, 0 < i →
  ∑ᶠ u ∈ {u : Pl L | u.under (𝓞 F) = P}, (if u.asIdeal.inertiaDeg (𝓞 F) ∣ i then e u ^ (i / u.asIdeal.inertiaDeg (𝓞 F)) *
    ((u.asIdeal.inertiaDeg (𝓞 F) : ℂ) * a.sum fun x c => c * ((ev {x.1} u).map (· ^ (i / u.asIdeal.inertiaDeg (𝓞 F)))).sum) else 0) = 0
def St_i1 : Prop := ProductsFromTransfers.I_i1

end GeneralLinearForms.EisensteinSums
