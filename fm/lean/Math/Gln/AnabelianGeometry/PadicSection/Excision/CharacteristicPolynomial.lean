import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open Polynomial Module

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem charpoly_eq_restrict_mul_mapQ [Infinite K] [FiniteDimensional K M] (S : End K M)
    {U : Submodule K M} (h : U ≤ U.comap S) :
    S.charpoly = (S.restrict h).charpoly * (U.mapQ U S h).charpoly := by
  refine Polynomial.funext fun t => ?_
  simp only [eval_mul, LinearMap.eval_charpoly]
  rw [LinearMap.det_eq_det_mul_det U (algebraMap K _ t - S) fun m hm =>
    U.sub_mem (U.smul_mem t hm) (h hm)]
  congr 2
  ext
  rfl

theorem charpoly_dvd_pow_finrank [FiniteDimensional K M] {S : End K M} {Q : K[X]} (h : aeval S Q = 0) :
    S.charpoly ∣ Q ^ finrank K M := by
  let e := (Algebra.ofId K K[X]).mapMatrix.comp (LinearMap.toMatrixAlgEquiv (finBasis K M)).toAlgHom
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := X) (p := Q.map (algebraMap K K[X]))
  have key := congrArg (fun r => (-aeval (e S) r).det) hq
  simp only [map_sub, map_mul, aeval_C, aeval_X, aeval_map_algebraMap, aeval_algHom_apply, h, map_zero,
    eval_map_algebraMap, aeval_X_left_apply, ← neg_mul, neg_sub, sub_zero, Matrix.det_mul] at key
  rw [Algebra.algebraMap_eq_smul_one Q, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at key
  rw [← S.charpoly_toMatrix (finBasis K M)]
  exact ⟨_, key⟩

theorem exists_charpoly_mul_eq [Infinite K] [FiniteDimensional K N] {S : End K M} {T : End K N}
    {Q : K[X]} (f : M →ₗ[K] N) [FiniteDimensional K f.ker] (hf : ∀ m, f (S m) = T (f m))
    (hker : ∀ m ∈ f.ker, S m = m) (hQ : ∀ n, aeval T Q n ∈ f.range) :
    ∃ (_ : FiniteDimensional K M) (b : K[X]), b.Monic ∧ b ∣ Q ^ finrank K N ∧
      S.charpoly * b = (X - 1) ^ finrank K f.ker * T.charpoly := by
  have := f.quotKerEquivRange.symm.finiteDimensional
  have : FiniteDimensional K M := .of_submodule_quotient f.ker
  have hS : f.ker ≤ f.ker.comap S := fun m hm => by rwa [Submodule.mem_comap, hker m hm]
  have hT : f.range ≤ f.range.comap T := by rintro _ ⟨m, rfl⟩; exact ⟨S m, hf m⟩
  refine ⟨this, (f.range.mapQ _ T hT).charpoly, LinearMap.charpoly_monic _,
    (charpoly_dvd_pow_finrank ?_).trans (pow_dvd_pow Q f.range.finrank_quotient_le), ?_⟩
  · have key (R : K[X]) (n : N) :
        aeval (f.range.mapQ _ T hT) R (f.range.mkQ n) = f.range.mkQ (aeval T R n) := by
      induction R using Polynomial.induction_on' with
      | add R R' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | monomial i a => rw [aeval_monomial, ← Submodule.mapQ_pow]; simp
    ext n
    exact (key Q n).trans ((Submodule.Quotient.mk_eq_zero _).2 (hQ n))
  · have h₁ : S.restrict hS = (1 : End K f.ker) := by ext m; exact hker m m.2
    have h₂ : f.quotKerEquivRange.conj (f.ker.mapQ _ S hS) = T.restrict hT := by
      ext n
      obtain ⟨m, rfl⟩ := (f.quotKerEquivRange.surjective.comp f.ker.mkQ_surjective) n
      simp [hf]
    rw [charpoly_eq_restrict_mul_mapQ S hS, charpoly_eq_restrict_mul_mapQ T hT, h₁, ← h₂,
      LinearEquiv.charpoly_conj, LinearMap.charpoly_one, mul_assoc]

end MainClauses.AnabelianReciprocity.PadicSection.Excision
