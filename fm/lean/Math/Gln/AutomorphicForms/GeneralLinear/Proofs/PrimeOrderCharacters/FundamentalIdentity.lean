import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CyclotomicExtensions
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.DecompositionDegree
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.PushforwardSeriesTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.MaximalExponentMatching

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderChebotarev
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.NumberFieldPlaces

theorem ncard_places_above_mul_inertiaDeg_eq_finrank {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L]
    (W : Pl L) (hI : W.asIdeal.inertia Gal(L/k) = ⊥) :
    {x : Pl L | x.under (𝓞 k) = W.under (𝓞 k)}.ncard * W.asIdeal.inertiaDeg (𝓞 k) = Module.finrank k L := by
  have : W.asIdeal.LiesOver (W.under (𝓞 k)).asIdeal := ⟨rfl⟩
  have : W.asIdeal.IsPrime := W.isPrime
  have : (W.under (𝓞 k)).asIdeal.IsPrime := (W.under (𝓞 k)).isPrime
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/k))
    (W.under (𝓞 k)).asIdeal W.asIdeal
  rw [hI, Subgroup.card_bot, mul_one, IsGalois.card_aut_eq_finrank] at h
  rw [GeneralLinearForms.Proofs₂.DecompositionDegree.ncard_fiber]
  exact h

end GeneralLinearForms.Proofs₂.PrimeOrderChebotarev
