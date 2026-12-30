import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.RootLifting
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.IdealOfForms

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

theorem GrdNineAInt_elem {k : Type} [Field k] [IsAlgClosed k] {r s e : ℕ} (Q : Fin s → MvPolynomial (Fin r) k)
    (he : 1 ≤ e) (hQh : ∀ j, (Q j).IsHomogeneous e)
    (hQ0 : ∀ t : Fin r → k, (∀ j, eval t (Q j) = 0) → t = 0) (g : MvPolynomial (Fin r) k) :
    (aeval Q : MvPolynomial (Fin s) k →ₐ[k] MvPolynomial (Fin r) k).toRingHom.IsIntegralElem g := by
  classical
  let _ : Algebra (MvPolynomial (Fin s) k) (MvPolynomial (Fin r) k) := (aeval Q).toRingHom.toAlgebra
  have hsmul : ∀ (a : MvPolynomial (Fin s) k) (b : MvPolynomial (Fin r) k), a • b = aeval Q a * b :=
    fun a b => Algebra.smul_def a b
  obtain ⟨N, hN⟩ := GrdNineAIntBasic_pow Q hQ0
  set D := r * N + 1 with hD
  let S : Finset (MvPolynomial (Fin r) k) := Finset.univ.image
    (fun f : Fin r → Fin D => monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))) (1 : k))
  let M := Submodule.span (MvPolynomial (Fin s) k) (S : Set (MvPolynomial (Fin r) k))
  have hmono : ∀ m : Fin r →₀ ℕ, ∑ i, m i < D → ∀ c : k, monomial m c ∈ M := by
    intro m hm c
    have h1 : monomial m c = (C c : MvPolynomial (Fin s) k) • monomial m (1 : k) := by
      rw [hsmul, aeval_C, algebraMap_eq, C_mul_monomial, mul_one]
    rw [h1]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨fun i => ⟨m i, lt_of_le_of_lt
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hm⟩, ?_⟩
    congr 1
    ext i
    simp
  have hhom : ∀ d, ∀ g : MvPolynomial (Fin r) k, g.IsHomogeneous d → g ∈ M := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro g hg
    by_cases hdD : d < D
    · rw [g.as_sum]
      refine M.sum_mem (fun m hm => hmono m ?_ _)
      have := hg (mem_support_iff.mp hm)
      have h2 : ∑ i, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
      omega
    · have hgI : g ∈ Ideal.span (Set.range Q) := GrdNineAIntBasic_big _ N hN g d hg (by omega)
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hgI
      rw [← homogeneousComponent_eq_self hg, ← hc, map_sum]
      refine M.sum_mem (fun j _ => ?_)
      rw [homogeneousComponent_mul_isHomogeneous _ _ e d (hQh j)]
      split_ifs with hed
      · have h3 : homogeneousComponent (d - e) (c j) * Q j =
            (X j : MvPolynomial (Fin s) k) • homogeneousComponent (d - e) (c j) := by
          rw [hsmul, aeval_X, mul_comm]
        rw [h3]
        exact M.smul_mem _ (ih (d - e) (by omega) _ (homogeneousComponent_isHomogeneous _ _))
      · exact M.zero_mem
  have hall : ∀ g, g ∈ M := by
    intro g
    rw [← sum_homogeneousComponent (φ := g)]
    exact M.sum_mem (fun i _ => hhom i _ (homogeneousComponent_isHomogeneous i g))
  have : Module.Finite (MvPolynomial (Fin s) k) (MvPolynomial (Fin r) k) :=
    ⟨⟨S, eq_top_iff.2 (fun g _ => hall g)⟩⟩
  exact Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) g

theorem GrdNineAInt_holds : PolynomialIntegralOverForms := by
  intro k _ _ r s e Q he hQh hQ0 g
  exact GrdNineAInt_elem Q he hQh hQ0 g

theorem GrdNineAInt_lift : LinearFormMonicEquationOverForms := GrdNineALift_of_int GrdNineAInt_holds

end G
end PadicSections
