import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat
open Polynomial

theorem mulVec_aeval_of_eigen {Ω ι : Type} [Field Ω] [Fintype ι] [DecidableEq ι] (N : Matrix ι ι Ω)
    (μ : Ω) (v : ι → Ω) (hv : N.mulVec v = μ • v) (q : Polynomial Ω) :
    (aeval N q).mulVec v = q.eval μ • v := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial n a _ =>
    have hpow : ∀ m : ℕ, (N ^ m).mulVec v = μ ^ m • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ, mul_comm]
    rw [map_mul, aeval_C, aeval_X_pow, ← Matrix.mulVec_mulVec, hpow, Matrix.mulVec_smul,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      eval_mul, eval_C, eval_pow, eval_X, mul_comm]

theorem trace_integral {A K R : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [IsIntegrallyClosed A]
    [CommRing R] [Algebra K R] [Algebra A R] [IsScalarTower A K R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K R) (x : R) (hx : IsIntegral A x) :
    ∃ a : A, algebraMap A K a = Algebra.trace K R x := by
  obtain ⟨p, hpm, hp⟩ := hx
  let Ω := AlgebraicClosure K
  let N := Algebra.leftMulMatrix b x
  let N' := N.map (algebraMap K Ω)
  have hN : aeval N (p.map (algebraMap A K)) = 0 := by
    have : aeval x (p.map (algebraMap A K)) = 0 := by
      rw [aeval_map_algebraMap]
      exact hp
    show aeval (Algebra.leftMulMatrix b x) _ = 0
    rw [Polynomial.aeval_algHom_apply, this, map_zero]
  have hN' : aeval N' (p.map (algebraMap A Ω)) = 0 := by
    have h1 : p.map (algebraMap A Ω) = (p.map (algebraMap A K)).map (algebraMap K Ω) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [h1, Polynomial.aeval_map_algebraMap]
    change aeval ((Algebra.ofId K Ω).mapMatrix N) _ = 0
    rw [Polynomial.aeval_algHom_apply, hN, map_zero]
  have hroot : ∀ μ ∈ N'.charpoly.roots, IsIntegral A μ := by
    intro μ hμ
    have hr : N'.charpoly.IsRoot μ := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hμ
    have hdet : (Matrix.scalar ι μ - N').det = 0 := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hr
      exact hr
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hev : N'.mulVec v = μ • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      rw [← hv]
      simp [Matrix.scalar_apply, Matrix.smul_mulVec]
    have := mulVec_aeval_of_eigen N' μ v hev (p.map (algebraMap A Ω))
    rw [hN', Matrix.zero_mulVec] at this
    have h0 : (p.map (algebraMap A Ω)).eval μ = 0 := by
      by_contra hne
      exact hv0 (smul_eq_zero.1 this.symm |>.resolve_left hne)
    exact ⟨p, hpm, by rw [← Polynomial.eval_map]; exact h0⟩
  have htr : algebraMap K Ω (Algebra.trace K R x) = N'.charpoly.roots.sum := by
    rw [← Matrix.trace_eq_sum_roots_charpoly, Algebra.trace_eq_matrix_trace b x]
    simp [N', N, Matrix.trace, Matrix.map_apply]
  have hint : IsIntegral A (Algebra.trace K R x) := by
    rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Ω).injective, htr]
    exact IsIntegral.multiset_sum hroot
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨a, ha⟩

end ArtinGaloisProofs.PowerSeriesExtensionFlat
