import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.LatticeClearDenominators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices

theorem exists_basis_den {K0 V O : Type} [Field K0] [AddCommGroup V] [Module K0 V] [FiniteDimensional K0 V]
    (D : Subring K0) (frac : ∀ z : K0, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a)
    {r : ℕ} (g : Fin r → V) (span : Submodule.span K0 (Set.range g) = ⊤) (f : O → Module.End K0 V)
    (stable : ∀ T a, ∃ c : Fin r → K0, (∀ b, c b ∈ D) ∧ f T (g a) = ∑ b, c b • g b) :
    ∃ (d : ℕ) (e : Module.Basis (Fin d) K0 V) (c : K0), c ∈ D ∧ c ≠ 0 ∧ ∀ T i j, c * LinearMap.toMatrix e e (f T) i j ∈ D := by
  classical
  let e := Module.finBasis K0 V
  have hspan : ∀ j, ∃ n : Fin r → K0, ∑ a, n a • g a = e j := by
    intro j
    have hj : e j ∈ Submodule.span K0 (Set.range g) := by rw [span]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun K0).mp hj
  choose n hn using hspan
  choose cT hcD hcE using stable
  obtain ⟨c1, hc1D, hc10, hc1⟩ :=
    clear_fun D frac (fun p : Fin (Module.finrank K0 V) × Fin r => n p.1 p.2)
  obtain ⟨c2, hc2D, hc20, hc2⟩ :=
    clear_fun D frac (fun p : Fin r × Fin (Module.finrank K0 V) => e.repr (g p.1) p.2)
  refine ⟨Module.finrank K0 V, e, c1 * c2, D.mul_mem hc1D hc2D, mul_ne_zero hc10 hc20, ?_⟩
  intro T i j
  have hentry : LinearMap.toMatrix e e (f T) i j =
      ∑ a, ∑ b, n j a * (cT T a b * e.repr (g b) i) := by
    rw [LinearMap.toMatrix_apply, ← hn j, map_sum]
    simp only [map_smul, hcE, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hentry, Finset.mul_sum]
  refine sum_mem fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_mem fun b _ => ?_
  have key : c1 * c2 * (n j a * (cT T a b * e.repr (g b) i)) =
      (c1 * n j a) * cT T a b * (c2 * e.repr (g b) i) := by ring
  rw [key]
  exact D.mul_mem (D.mul_mem (hc1 (j, a)) (hcD T a b)) (hc2 (b, i))

end ArtinAllFieldsProofs.ComplexesToMatrices
