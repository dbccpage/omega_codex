import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.IndependentForms
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

def PolynomialIntegralOverForms : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (r s e : ℕ)
    (Q : Fin s → MvPolynomial (Fin r) k), 1 ≤ e → (∀ j, (Q j).IsHomogeneous e) →
    (∀ t : Fin r → k, (∀ j, MvPolynomial.eval t (Q j) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin r) k,
      (aeval Q : MvPolynomial (Fin s) k →ₐ[k] MvPolynomial (Fin r) k).toRingHom.IsIntegralElem g

theorem GrdNineALift_of_int (hI : PolynomialIntegralOverForms) : LinearFormMonicEquationOverForms := by
  intro k _ _ r s e Q he hQh hQ0 hind δ
  classical
  let _ : Algebra (MvPolynomial (Fin s) k) (MvPolynomial (Fin r) k) := (aeval Q).toRingHom.toAlgebra
  have hAB : ∀ a : MvPolynomial (Fin s) k,
      algebraMap (MvPolynomial (Fin s) k) (MvPolynomial (Fin r) k) a = aeval Q a := fun a => rfl
  have : FaithfulSMul (MvPolynomial (Fin s) k) (MvPolynomial (Fin r) k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hind
  have hint : ∀ g : MvPolynomial (Fin r) k, IsIntegral (MvPolynomial (Fin s) k) g :=
    fun g => hI k r s e Q he hQh hQ0 g
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) (MvPolynomial (Fin r) k) := ⟨hint⟩
  set δp : MvPolynomial (Fin r) k := ∑ i, C (δ (fun j => if i = j then 1 else 0)) * X i with hδpdef
  have hδp : ∀ t, eval t δp = δ t := by
    intro t
    rw [LinearMap.pi_apply_eq_sum_univ δ t, hδpdef, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, eval_C, eval_X, smul_eq_mul, mul_comm]
  set f := minpoly (MvPolynomial (Fin s) k) δp with hfdef
  have hmon : f.Monic := minpoly.monic (hint δp)
  have hf0 : Polynomial.aeval δp f = 0 := minpoly.aeval _ δp
  have has := hmon.as_sum
  refine ⟨f.natDegree, fun i => f.coeff i, ?_, ?_⟩
  · intro t
    have h1 := congrArg (eval t) hf0
    rw [has] at h1
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hAB,
      map_zero] at h1
    simp only [GrdNineADropBasic_eval_aeval, hδp] at h1
    rw [Fin.sum_univ_eq_sum_range (fun i => eval (fun j => eval t (Q j)) (f.coeff i) * δ t ^ i)]
    exact h1
  · intro y ρ hρ
    let ev : Polynomial (MvPolynomial (Fin s) k) →+* k := Polynomial.eval₂RingHom (eval y) ρ
    have hevf : ev f = 0 := by
      rw [has]
      simp only [ev, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [← Fin.sum_univ_eq_sum_range (fun i => eval y (f.coeff i) * ρ ^ i)]
      exact hρ
    let g := Polynomial.aeval (R := MvPolynomial (Fin s) k) δp
    have hker : ∀ p, g p = 0 → ev p = 0 := by
      intro p hp
      obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd (hint δp) hp
      rw [map_mul, ← hfdef, hevf, zero_mul]
    let gr := g.rangeRestrict
    have hsurj : Function.Surjective gr := AlgHom.rangeRestrict_surjective g
    let ψ := RingHom.liftOfSurjective (gr : Polynomial (MvPolynomial (Fin s) k) →+* g.range) hsurj
      ⟨ev, fun p hp => by
        rw [RingHom.mem_ker] at hp ⊢
        apply hker
        have := congrArg Subtype.val hp
        simpa [gr] using this⟩
    have hψ : ∀ p, ψ (gr p) = ev p := fun p =>
      RingHom.liftOfSurjective_comp_apply _ hsurj _ p
    have hP : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
    have : Algebra.IsIntegral g.range (MvPolynomial (Fin r) k) :=
      Algebra.IsIntegral.tower_top (MvPolynomial (Fin s) k)
    obtain ⟨Qp, -, hQp, hcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ψ)
      (⊥ : Ideal (MvPolynomial (Fin r) k)) (by
        intro x hx
        rw [Ideal.mem_comap, Ideal.mem_bot] at hx
        have hx0 : x = 0 := Subtype.val_injective hx
        rw [hx0]; exact (RingHom.ker ψ).zero_mem)
    have hmem : ∀ p, ev p = 0 → g p ∈ Qp := by
      intro p hp
      have h1 : gr p ∈ RingHom.ker ψ := by rw [RingHom.mem_ker, hψ, hp]
      rw [← hcomap, Ideal.mem_comap] at h1
      exact h1
    obtain ⟨t, ht⟩ : ∃ t, t ∈ zeroLocus k Qp := by
      by_contra hc
      have hempty : zeroLocus k Qp = ∅ := Set.eq_empty_iff_forall_notMem.2 (fun t ht => hc ⟨t, ht⟩)
      have h2 := vanishingIdeal_zeroLocus_eq_radical (K := k) Qp
      rw [hempty, vanishingIdeal_empty] at h2
      exact hQp.ne_top (Ideal.radical_eq_top.1 h2.symm)
    rw [mem_zeroLocus_iff] at ht
    refine ⟨t, fun j => ?_, ?_⟩
    · have h3 := ht _ (hmem (Polynomial.C (X j - C (y j))) (by simp [ev]))
      simp only [g, Polynomial.aeval_C, hAB, map_sub, aeval_X, aeval_C, algebraMap_eq] at h3
      exact sub_eq_zero.1 h3
    · have h3 := ht _ (hmem (Polynomial.X - Polynomial.C (C ρ)) (by simp [ev]))
      simp only [g, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hAB,
        aeval_C, algebraMap_eq] at h3
      rw [show (aeval t) δp = eval t δp from rfl, hδp, Algebra.algebraMap_self, RingHom.id_apply] at h3
      exact sub_eq_zero.1 h3

end G
end PadicSections
