import Mathlib

namespace PadicSections
namespace G
namespace ConstantMinpolyDegree

open Polynomial

theorem coeff_mem {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (S : Subalgebra F Ω)
    {p : Polynomial Ω} (hm : p.Monic) (hs : p.Splits) (hr : ∀ r ∈ p.roots, r ∈ S) (k : ℕ) :
    p.coeff k ∈ S := by
  rcases le_or_gt k p.natDegree with h | h
  · rw [coeff_eq_esymm_roots_of_splits hs h, hm.leadingCoeff, one_mul]
    refine S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) ?_
    unfold Multiset.esymm
    refine S.multiset_sum_mem fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    refine S.multiset_prod_mem fun y hy => hr y ?_
    exact Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy
  · rw [coeff_eq_zero_of_natDegree_lt h]; exact S.zero_mem

theorem deg_eq {F K Ω : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra K Ω]
    [Algebra F Ω] [IsScalarTower F K Ω] [IsAlgClosed Ω]
    (hcl : ∀ a : K, IsAlgebraic F a → a ∈ Set.range (algebraMap F K))
    {θ : Ω} (hθ : IsIntegral F θ) :
    (minpoly K θ).natDegree = (minpoly F θ).natDegree := by
  have hθK : IsIntegral K θ := hθ.tower_top
  have hpm : (minpoly K θ).Monic := minpoly.monic hθK
  have hdvd : minpoly K θ ∣ (minpoly F θ).map (algebraMap F K) :=
    minpoly.dvd_map_of_isScalarTower F K θ
  have hq0 : (minpoly K θ).map (algebraMap K Ω) ≠ 0 := (hpm.map _).ne_zero
  have hroot : ∀ r ∈ ((minpoly K θ).map (algebraMap K Ω)).roots, r ∈ integralClosure F Ω := by
    intro r hr
    have h1 : IsRoot ((minpoly K θ).map (algebraMap K Ω)) r := (mem_roots hq0).1 hr
    obtain ⟨g, hg⟩ := hdvd
    have h2 : ((minpoly F θ).map (algebraMap F Ω)).eval r = 0 := by
      rw [IsScalarTower.algebraMap_eq F K Ω, ← map_map, hg, Polynomial.map_mul, eval_mul]
      rw [IsRoot.def] at h1
      rw [h1, zero_mul]
    show IsIntegral F r
    exact ⟨minpoly F θ, minpoly.monic hθ, by rwa [eval₂_eq_eval_map]⟩
  have hcoef : ∀ n, (minpoly K θ).coeff n ∈ Set.range (algebraMap F K) := by
    intro n
    have h1 := coeff_mem (integralClosure F Ω) (hpm.map _) (IsAlgClosed.splits _) hroot n
    rw [coeff_map] at h1
    have h2 : IsIntegral F ((minpoly K θ).coeff n) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom F K Ω) (algebraMap K Ω).injective).1 h1
    exact hcl _ h2.isAlgebraic
  have hl : minpoly K θ ∈ lifts (algebraMap F K) := (lifts_iff_coeff_lifts _).2 hcoef
  obtain ⟨g, hgm, hgd, hgmo⟩ := lifts_and_degree_eq_and_monic hl hpm
  have hg0 : aeval θ g = 0 := by
    rw [← aeval_map_algebraMap K, hgm, minpoly.aeval]
  apply le_antisymm
  · have := natDegree_le_of_dvd hdvd ((minpoly.monic hθ).map _).ne_zero
    rwa [natDegree_map] at this
  · have := minpoly.min F θ hgmo hg0
    rw [hgd] at this
    exact natDegree_le_natDegree this

end ConstantMinpolyDegree
end G
end PadicSections
