import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.FourierTransformGaussSum

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem heckeFourierTransform_poisson_summation {R : Type} [Field R] [Finite ka]
    (hres : ∀ V : B.HPlace ka K, Finite (PlaceResidueField ka K V)) {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (ψ : AddChar ka R) (hψ : ψ ≠ 1)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (D : B.HDiv ka K)
    (f : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) :
    ((riemannRochFinset (K0 - D - fD f)).card : R) * ∑ a ∈ riemannRochFinset (D + fD f), heckeFourierTransform ψ om pi K0 D f ch a =
      ((riemannRochFinset (D + fD f)).card : R) * ∑ b ∈ riemannRochFinset (K0 - D), ∑ᶠ u : (∀ w : f, (PlaceResidueField ka K w.1)ˣ),
        (if conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - fD f)
          then (((ch (residueLiftIdele f u))⁻¹ : Rˣ) : R) else 0) := by
  have : ∀ w : f, Finite (PlaceResidueField ka K w.1)ˣ := fun w => by
    have := hres w.1; exact Finite.of_injective _ Units.val_injective
  letI : Fintype (∀ w : f, (PlaceResidueField ka K w.1)ˣ) := Fintype.ofFinite _
  unfold heckeFourierTransform
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm, Finset.sum_comm (s := riemannRochFinset (K0 - D))]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, sum_addChar_conductorRepartition hW hfd ψ hψ hpi D f u]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_close_to_conductorRepartition hfd hpi K0 D f u]
  split_ifs <;> push_cast <;> ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
