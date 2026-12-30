import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Ch ArtinAllFields.Cx
variable {p N : ℕ} {E K R G : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [CommRing R] [Group G]
  [MulSemiringAction G K] [SMulCommClass G E K]

def IsKerOf (P : Set (Pl E)) (χ : Eˣ →* R) (μ : Set (Af E) → R) (e : EqKer N K R G) : Prop :=
  ∃ (d : ℕ) (b : Module.Basis (Fin d) E K) (c : _), (Kron.lin ((Fin N × Fin N) × Fin d) P χ).IsCocycle (Fintype.card ((Fin N × Fin N) × Fin d)) c ∧
    Kron.HasSymbol P μ c ∧ e = resKer b P (absKer c)

structure IsBase (X : Side p K) (P : Set (Pl E)) (χ : Eˣ →* R) (μ : Set (Af E) → R) : Prop where
  char : (p : R) = 0
  rank : Module.finrank ℚ E = 2
  ne : P.Nonempty
  side : X.P = Kron.above K P
  one : ∀ a : Kˣ, χ (Units.map (Algebra.norm E) a) = 1
  unit : ∃ U, Kron.IsTest (Kron.punct P) U ∧ IsUnit (μ U)

end ArtinAllFields.SphereSpectrum.BrauerQuotient
