import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PoissonTerms

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem sum_riemannRochFinset_ite_eq_zero {R : Type} [CommRing R] [Finite ka]
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (D : B.HDiv ka K) (P : Prop)
    [Decidable P] :
    ∑ a ∈ riemannRochFinset D, (if a = 0 ∧ P then (1 : R) else 0) = if P then 1 else 0 := by
  by_cases hP : P
  · simp only [hP, and_true, if_true]
    rw [Finset.sum_ite_eq' (riemannRochFinset D) (0 : K) (fun _ => (1 : R)), if_pos (zero_mem_riemannRochFinset hfd D)]
  · simp [hP]

theorem poisson_identity_exactOrder {l : ℕ} [Fact l.Prime] [Finite ka]
    (hres : ∀ V : B.HPlace ka K, Finite (PlaceResidueField ka K V)) {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (ψ : AddChar ka (PadicAlgCl l))
    (hψ : ψ ≠ 1) {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* (PadicAlgCl l)ˣ}
    (hch : IsHecke M ch) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) (D : B.HDiv ka K) :
    ((riemannRochFinset (K0 - D - fD (HeckeConductorPlaces M ch))).card : PadicAlgCl l) *
        ((∑ a ∈ (riemannRochFinset (D + fD (HeckeConductorPlaces M ch))).filter (fun a =>
            a ≠ 0 ∧ ∀ V ∈ HeckeConductorPlaces M ch, chosenDivisor (ka := ka) a V = -((D + fD (HeckeConductorPlaces M ch)) V)),
            (((ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ : (PadicAlgCl l)ˣ) : PadicAlgCl l)) *
          ((ch (piE pi (-K0 - fD (HeckeConductorPlaces M ch))) : PadicAlgCl l) * HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch)) +
          (if HeckeConductorPlaces M ch = ∅ then 1 else 0)) =
      ((riemannRochFinset (D + fD (HeckeConductorPlaces M ch))).card : PadicAlgCl l) *
        ((∑ b ∈ (riemannRochFinset (K0 - D)).filter (fun b =>
            b ≠ 0 ∧ ∀ V ∈ HeckeConductorPlaces M ch, chosenDivisor (ka := ka) b V = -((K0 - D) V)),
            ((ch (piE pi (chosenDivisor (ka := ka) b)) : (PadicAlgCl l)ˣ) : PadicAlgCl l)) +
          (if HeckeConductorPlaces M ch = ∅ then 1 else 0)) := by
  have h := heckeFourierTransform_poisson_summation hres hW hfd ψ hψ hpi D (HeckeConductorPlaces M ch) ch
  rw [Finset.sum_congr rfl fun a ha => heckeFourierTransform_eq_ite hW ψ hch hpi hu hd D
      (by rw [mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄] at ha; exact ha),
    Finset.sum_congr rfl fun b hb => poisson_dual_term_eq_ite hch hpi hu hd K0 D
      (by rw [mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄] at hb; exact hb)] at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_riemannRochFinset_ite_eq_zero hfd, sum_riemannRochFinset_ite_eq_zero hfd,
    ← Finset.sum_filter, ← Finset.sum_filter] at h
  rw [Finset.sum_mul, ← h]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
