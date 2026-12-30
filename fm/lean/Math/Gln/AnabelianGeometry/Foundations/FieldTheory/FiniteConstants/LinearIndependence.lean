import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G

theorem cFinCoreA_linIndep {K F ι κ : Type} [Field K] [Field F] [Algebra K F]
    (A : Subalgebra K F) [Algebra.IsAlgebraic K A]
    {x : ι → F} (hx : AlgebraicIndependent K x) {b : κ → A} (hb : LinearIndependent K b) :
    LinearIndependent (Algebra.adjoin K (Set.range x)) (fun i => (b i : F)) := by
  have hA : AlgebraicIndependent A x := hx.extendScalars A
  rw [linearIndependent_iff']
  intro t g hg i hi
  have hex : ∀ j, ∃ P : MvPolynomial ι K, MvPolynomial.aeval x P = (g j : F) := fun j => by
    have h : (g j : F) ∈ (MvPolynomial.aeval x : MvPolynomial ι K →ₐ[K] F).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (g j).2
    exact (AlgHom.mem_range _).1 h
  choose P hP using hex
  have hg' : ∑ j ∈ t, (b j : F) * (g j : F) = 0 := by
    simpa [Subalgebra.smul_def, mul_comm] using hg
  set Q : MvPolynomial ι A :=
    ∑ j ∈ t, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap K A) (P j) with hQdef
  have hQ : MvPolynomial.aeval x Q = 0 := by
    simp only [hQdef, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap, hP]
    simpa using hg'
  have hQ0 : Q = 0 := by
    have hinj : Function.Injective (MvPolynomial.aeval x : MvPolynomial ι A →ₐ[A] F) := hA
    exact hinj (by rw [hQ, map_zero])
  have hc : ∀ m, (P i).coeff m = 0 := by
    intro m
    have h1 := congrArg (MvPolynomial.coeff m) hQ0
    simp only [hQdef, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_map,
      CompatibilityTheory.MvPolynomial.coeff_zero] at h1
    have h2 : ∑ j ∈ t, (P j).coeff m • b j = 0 := by
      simpa [Algebra.smul_def, mul_comm] using h1
    exact linearIndependent_iff'.mp hb t (fun j => (P j).coeff m) h2 i hi
  have hPi : P i = 0 := CompatibilityTheory.MvPolynomial.ext _ _ (fun m => by simpa using hc m)
  apply Subtype.ext
  rw [← hP i, hPi, map_zero]
  rfl

open IntermediateField.algebraAdjoinAdjoin in
theorem cFinCoreA_linIndepE {K F ι κ : Type} [Field K] [Field F] [Algebra K F]
    (A : Subalgebra K F) [Algebra.IsAlgebraic K A]
    {x : ι → F} (hx : AlgebraicIndependent K x) {b : κ → A} (hb : LinearIndependent K b) :
    LinearIndependent (IntermediateField.adjoin K (Set.range x)) (fun i => (b i : F)) :=
  (LinearIndependent.iff_fractionRing (Algebra.adjoin K (Set.range x))
    (IntermediateField.adjoin K (Set.range x))).mp (cFinCoreA_linIndep A hx hb)

end G
end PadicSections
