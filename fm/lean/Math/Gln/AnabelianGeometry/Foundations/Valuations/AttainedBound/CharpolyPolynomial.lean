import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.CharpolyForms

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineAPol_interp {k K : Type} [Field k] [Infinite k] [Field K] [Algebra k K]
    (R : Submodule k K) (F : K[X]) (hF : ∀ a : k, F.eval (algebraMap k K a) ∈ R) :
    ∀ n, F.coeff n ∈ R := by
  classical
  intro n
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 (fun ℓ => ?_)
  set G : k[X] := ∑ m ∈ F.support, monomial m (ℓ (R.mkQ (F.coeff m))) with hG
  have hGe : ∀ a, G.eval a = 0 := by
    intro a
    have h1 := hF a
    rw [← Submodule.Quotient.mk_eq_zero] at h1
    have h2 := congrArg ℓ h1
    rw [map_zero] at h2
    rw [← h2, hG, eval_finsetSum, eval_eq_sum]
    show _ = ℓ (R.mkQ _)
    rw [Polynomial.sum_def, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [eval_monomial]
    have h3 : F.coeff m * algebraMap k K a ^ m = (a ^ m) • F.coeff m := by
      rw [Algebra.smul_def, map_pow, mul_comm]
    rw [h3, map_smul, map_smul, smul_eq_mul, mul_comm]
  have hG0 : G = 0 := Polynomial.funext (fun a => by rw [hGe a, eval_zero])
  by_cases hn : n ∈ F.support
  · have := congrArg (fun P => P.coeff n) hG0
    simp only [hG, finsetSum_coeff, coeff_monomial, coeff_zero] at this
    rw [Finset.sum_eq_single n] at this
    · simpa using this
    · intro b _ hb; rw [if_neg hb]
    · intro h; exact absurd hn h
  · rw [notMem_support_iff.mp hn, Submodule.Quotient.mk_zero, map_zero]

theorem GrdNineAPol_main (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (z : L)
    (hS : GrdSet (k₁ := k₁) p z) [Module.Finite (IntermediateField.adjoin k₁ {z}) L] (y : L)
    (hy : y ∈ adjoinIntegralClosure (k₁ := k₁) z) (i : ℕ) : ∃ P : Polynomial k₁,
        (((LinearMap.charpoly (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L y)).coeff i :
          IntermediateField.adjoin k₁ {z}) : L) = Polynomial.aeval z P := by
  classical
  have : IsAlgClosed k₁ := hS.1
  have htr : Transcendental k₁ z := hS.2.2.2.2.2.1
  set K := IntermediateField.adjoin k₁ {z}
  set zK : K := IntermediateField.AdjoinSimple.gen k₁ z with hzK
  have hzL : (zK : L) = z := IntermediateField.AdjoinSimple.algebraMap_gen k₁ z
  have haev : ∀ P : Polynomial k₁, ((Polynomial.aeval zK P : K) : L) = Polynomial.aeval z P := by
    intro P
    rw [← hzL]
    exact (Polynomial.aeval_algHom_apply K.val zK P).symm
  let _ : Algebra (Polynomial k₁) K := (Polynomial.aeval zK).toRingHom.toAlgebra
  let _ : Algebra (Polynomial k₁) L := (Polynomial.aeval z).toRingHom.toAlgebra
  have hK : ∀ P, algebraMap (Polynomial k₁) K P = Polynomial.aeval zK P := fun _ => rfl
  have hL : ∀ P, algebraMap (Polynomial k₁) L P = Polynomial.aeval z P := fun _ => rfl
  have : IsScalarTower (Polynomial k₁) K L :=
    IsScalarTower.of_algebraMap_eq (fun P => (haev P).symm)
  have hinjK : Function.Injective (algebraMap (Polynomial k₁) K) := by
    intro P Q h
    apply transcendental_iff_injective.1 htr
    rw [← haev, ← haev]
    exact congrArg Subtype.val h
  have : FaithfulSMul (Polynomial k₁) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjK
  have : IsFractionRing (Polynomial k₁) K := IsFractionRing.of_field _ _ (fun x => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k₁) (α := z) (x : L)).1 x.2
    refine ⟨r, s, Subtype.val_injective ?_⟩
    rw [IntermediateField.coe_div, hK, hK, haev, haev]
    exact hrs)
  have hyR : IsIntegral (Polynomial k₁) y := by
    obtain ⟨q0, hq0m, hq0⟩ := hy
    have hmemS : ∀ P : Polynomial k₁, Polynomial.aeval z P ∈ Algebra.adjoin k₁ {z} := fun P => by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨P, rfl⟩
    let f : Polynomial k₁ →+* Algebra.adjoin k₁ {z} :=
      ((Polynomial.aeval z).codRestrict (Algebra.adjoin k₁ {z}) hmemS).toRingHom
    have hf : Function.Surjective f := by
      intro s
      have hs : (s : L) ∈ (Polynomial.aeval (R := k₁) z).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact s.2
      obtain ⟨P, hP⟩ := hs
      exact ⟨P, Subtype.ext hP⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.map_surjective f hf q0) hq0m
    refine ⟨q, hqm, ?_⟩
    have hcomp : algebraMap (Polynomial k₁) L = (algebraMap (Algebra.adjoin k₁ {z}) L).comp f := by
      ext P <;> rfl
    rw [hcomp, ← Polynomial.eval₂_map, hq]
    exact hq0
  set χ := LinearMap.charpoly (Algebra.lmul K L y) with hχ
  set R : Submodule k₁ K := Subalgebra.toSubmodule (Polynomial.aeval zK).range
  have hval : ∀ a : k₁, χ.eval (algebraMap k₁ K a) ∈ R := by
    intro a
    have h1 : χ.eval (algebraMap k₁ K a) = Algebra.norm K (algebraMap k₁ L a - y) := by
      have h0 : Algebra.lmul K L (algebraMap k₁ L a - y) =
          algebraMap K (Module.End K L) (algebraMap k₁ K a) - Algebra.lmul K L y := by
        rw [map_sub, IsScalarTower.algebraMap_apply k₁ K L, Algebra.lmul_algebraMap]
        rfl
      rw [hχ, LinearMap.eval_charpoly, Algebra.norm_apply, h0]
    have h2 : IsIntegral (Polynomial k₁) (algebraMap k₁ L a - y) := by
      have : algebraMap k₁ L a = algebraMap (Polynomial k₁) L (Polynomial.C a) := by
        rw [hL, Polynomial.aeval_C]
      rw [this]
      exact isIntegral_algebraMap.sub hyR
    have h3 := Algebra.isIntegral_norm K h2
    obtain ⟨P, hP⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Polynomial k₁) (K := K)).1 h3
    rw [h1, Subalgebra.mem_toSubmodule, AlgHom.mem_range]
    exact ⟨P, hP⟩
  have h4 := GrdNineAPol_interp R χ hval i
  rw [Subalgebra.mem_toSubmodule, AlgHom.mem_range] at h4
  obtain ⟨P, hP⟩ := h4
  exact ⟨P, by rw [← hP, haev]⟩

theorem GrdNineAPol_holds : CharpolyCoeffPolynomial := by
  intro k₁ L _ _ _ p z hS _ y hy i
  exact GrdNineAPol_main k₁ L p z hS y hy i

theorem GrdNineAPol_coord : CharpolyCoeffInCoordinates := GrdNineACoord_of_pol GrdNineAPol_holds

end G
end PadicSections
