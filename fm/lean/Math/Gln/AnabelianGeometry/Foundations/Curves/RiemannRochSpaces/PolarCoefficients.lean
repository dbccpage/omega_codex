import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DiscPlacesInjective
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.CoefficientShift
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.ValuationCriterion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.PoleBoundCriterion
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem coeff_mul_expansion_discParameter_pow (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (y : K) : ∀ (m : ℕ) (n : ℤ),
    C.co (y * X.ex (X.ta j) ^ m) j n = C.co y j (n - m) := by
  intro m
  induction m with
  | zero => intro n; simp
  | succ m ih =>
    intro n
    rw [pow_succ, ← mul_assoc, coeff_mul_of_coeff_eq_single C (X.pl.2.2.2.2 j).2.2.2, ih, show n - 1 - (m : ℤ) = n - ((m + 1 : ℕ) : ℤ) by push_cast; ring]

theorem mul_monomial_mem_B_iff (y : K) (m : ℕ) :
    y * mo C (fun _ => (m : ℤ)) ∈ C.B ↔ ∀ j, ∀ n < -(m : ℤ), C.co y j n = 0 := by
  have hs : ∀ j n, C.co (y * mo C (fun _ => (m : ℤ))) j n = C.co y j (n - m) := fun j n =>
    coeff_mul_of_coeff_eq_single C (congrFun (coeff_monomial_eq_single C (fun _ => (m : ℤ))) j) y n
  rw [(C.ft _).2.1]
  constructor
  · intro h j n hn
    have := congrFun h (j, (-(n + m) - 1).toNat)
    simp only [po, Pi.zero_apply, hs] at this
    convert this using 2
    omega
  · intro h
    funext p
    simp only [po, Pi.zero_apply, hs]
    exact h _ _ (by omega)

end PadicSections.G.LocalCurveModels.Q.PoleBoundCriterion
