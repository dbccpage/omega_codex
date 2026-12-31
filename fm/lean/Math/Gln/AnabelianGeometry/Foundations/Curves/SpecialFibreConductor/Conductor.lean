import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Approximation
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem lift_poly (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (P : Polynomial κ) :
    ∃ x : IntegralClosureSubalgebra.I b u, ∀ i, rh M hM1 hu i x = aeval (M.red i u) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp; obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, fun i => by rw [map_add, hx, hy, map_add]⟩
  | monomial n c =>
    obtain ⟨c0, hc0⟩ := b.ok.2.1 c
    refine ⟨cst u c0 * ⟨u, IntegralClosureSubalgebra.mem_u u⟩ ^ n, fun i => ?_⟩
    rw [map_mul, map_pow, rh_cst_eq_algebraMap, hc0, aeval_monomial]; rfl
end M
end ZeroSetFiniteness
theorem conductorPolynomialExists_of_finite_of_span (hM1 : M1) (hNf : ComponentsFiniteOverLine) (hSp : ReductionsSpanComponents) : ConductorPolynomialExists := by
  intro l _ Ω κ F _ _ _ _ b M u hu
  choose N f _ hfspan using fun i => hNf l Ω κ F b M u hu i
  choose q hq0 a ha hra using fun p : (Σ i, Fin (N i)) =>
    hSp l Ω κ F b M u hu (Pi.single p.1 (f p.1 p.2) : ∀ j, M.Fb j)
  refine ⟨∏ p, q p, Finset.prod_ne_zero_iff.2 fun p _ => hq0 p, fun g hg => ?_⟩
  choose P hP using fun i => hfspan i (g i) fun W hW => hg ⟨i, W⟩ hW
  choose xc hxc using fun p : (Σ i, Fin (N i)) =>
    ZeroSetFiniteness.lift_poly M hM1 hu (P p.1 p.2 * ∏ p' ∈ Finset.univ.erase p, q p')
  let A : (Σ i, Fin (N i)) → IntegralClosureSubalgebra.I b u := fun p => ⟨a p, ha p⟩
  refine ⟨(∑ p, xc p * A p).1, (∑ p, xc p * A p).2, fun j => ?_⟩
  rw [← ZeroSetFiniteness.rh_eq_red M hM1 hu j, map_sum]
  have hterm : ∀ p : (Σ i, Fin (N i)), ZeroSetFiniteness.rh M hM1 hu j (xc p * A p) =
      aeval (M.red j u) (∏ p, q p) * (aeval (M.red j u) (P p.1 p.2) * (Pi.single p.1 (f p.1 p.2) : ∀ j, M.Fb j) j) := by
    intro p
    rw [map_mul, hxc, ZeroSetFiniteness.rh_eq_red, hra p j, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ p)]
    simp only [map_mul]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fintype.sum_sigma, Finset.sum_eq_single j]
  · rw [hP j]; congr 1; refine Finset.sum_congr rfl fun s _ => ?_; rw [Pi.single_eq_same]
  · intro i _ hij
    exact Finset.sum_eq_zero fun s _ => by rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h
end PadicSections.G.LocalCurveModels
