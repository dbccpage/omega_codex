import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.SeparatingElement
noncomputable section
open Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
namespace OrderSums
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
open Classical in
theorem ord_at {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : IsFunField K F) (u f : F) (E : HDiv K F)
    (hu : Transcendental K u) [Algebra.IsSeparable K⟮u⟯ F] [FiniteDimensional K⟮u⟯ F] (hD : IsPrincipalDivisorOf f E) (G H : K[X]) (hH : H ≠ 0) (d : ℕ)
    (hN : algebraMap K⟮u⟯ F (Algebra.norm K⟮u⟯ f) * aeval u H ^ d = aeval u G) (α : K) :
    (G.rootMultiplicity α : ℤ) - d * H.rootMultiplicity α = E.sum (fun Q n => if Val Q u α then n else 0) := by
  have hHu : aeval u H ≠ 0 := fun h => hu ⟨H, hH, h⟩
  have hn : algebraMap K⟮u⟯ F (Algebra.norm K⟮u⟯ f) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap K⟮u⟯ F).injective, Algebra.norm_eq_zero_iff]; exact hD.1
  have hGu : aeval u G ≠ 0 := by rw [← hN]; exact mul_ne_zero hn (pow_ne_zero _ hHu)
  have hG : G ≠ 0 := by rintro rfl; exact hGu (map_zero _)
  obtain ⟨G1, hG1, hG1d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG α
  obtain ⟨H1, hH1, hH1d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd H hH α
  have hG1a : G1.eval α ≠ 0 := fun h => hG1d (dvd_iff_isRoot.2 h)
  have hH1a : (H1 ^ d).eval α ≠ 0 := by rw [eval_pow]; exact pow_ne_zero _ (fun h => hH1d (dvd_iff_isRoot.2 h))
  have hua : u - algebraMap K F α ≠ 0 := by
    intro h; apply hu; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap α
  set μ := G.rootMultiplicity α
  set ν := H.rootMultiplicity α
  refine PadicSections.G.LocalCurveModels.orderOfNormSeparable_holds K F u f E α ((μ : ℤ) - d * ν) G1 (H1 ^ d) hF hu inferInstance hD hG1a hH1a ?_
  have e1 : aeval u G = (u - algebraMap K F α) ^ μ * aeval u G1 := by
    conv_lhs => rw [hG1]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have e2 : aeval u H = (u - algebraMap K F α) ^ ν * aeval u H1 := by
    conv_lhs => rw [hH1]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  rw [e1, e2, mul_pow, ← pow_mul] at hN
  rw [map_pow, zpow_sub₀ hua, zpow_natCast, ← Nat.cast_mul, zpow_natCast, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hua),
    ← hN, mul_comm d ν]
  ring
end OrderSums

namespace OrderSums
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem sum_count_eq_card_filter_mem {K : Type} [DecidableEq K] (A : Finset K) (M : Multiset K) : ∑ α ∈ A, M.count α = (M.filter (· ∈ A)).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.filter_cons]
    simp only [Multiset.count_cons, Finset.sum_add_distrib, ih]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp [add_comm]
open Classical in
theorem sum_swap {K L : Type} [Field K] [Field L] [Algebra K L] (D : HDiv K L) (u : L) (A : Finset K) :
    ∑ α ∈ A, D.sum (fun Q n => if Val Q u α then n else 0) = ∑ R ∈ D.support.filter (fun R => ∃ α ∈ A, Val R u α), D R := by
  simp only [Finsupp.sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases h : ∃ α ∈ A, Val R u α
  · obtain ⟨α, hα, hv⟩ := h
    rw [if_pos ⟨α, hα, hv⟩, Finset.sum_eq_single_of_mem α hα (fun β _ hβ => by
      rw [if_neg]; intro hv'; exact hβ (CompositePlace.val_uniq R.1 R.2.1 hv' hv)), if_pos hv]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun β hβ => by rw [if_neg]; intro hv; exact h ⟨β, hβ, hv⟩
theorem mem_range_of_root {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {h : k[X]} (hh : h ≠ 0) {α : K}
    (hα : (h.map (algebraMap k K)).IsRoot α) : α ∈ Set.range (algebraMap k K) := by
  have halg : IsAlgebraic k α := ⟨h, hh, by rwa [IsRoot.def, eval_map_algebraMap] at hα⟩
  have hirr := minpoly.irreducible halg.isIntegral
  exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
end OrderSums

namespace OrderSums
theorem hsum {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (U : ValuationSubring K) (hU : ∀ c : k, algebraMap k K c ∈ U)
    (h : k[X]) (hh : h ≠ 0) (A : Finset K) (hA : ∀ α ∈ A, U.valuation α < 1) (h0 : (0 : K) ∈ A) :
    ∑ α ∈ A, (h.map (algebraMap k K)).rootMultiplicity α = h.rootMultiplicity 0 := by
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · rw [← map_zero (algebraMap k K), ← eq_rootMultiplicity_map (algebraMap k K).injective]
  · intro α hα hα0
    apply rootMultiplicity_eq_zero
    intro hr
    obtain ⟨c, rfl⟩ := mem_range_of_root hh hr
    have hc : c ≠ 0 := by rintro rfl; exact hα0 (map_zero _)
    have := hA _ hα; rw [CompositePlace.cunit U hU hc] at this; exact lt_irrefl _ this
end OrderSums

namespace OrderSums
theorem gsum {K : Type} [Field K] (U : ValuationSubring K) (G : K[X]) (A : Finset K) (hA : ∀ α ∈ A, U.valuation α < 1)
    (hr : ∀ α ∈ G.roots, U.valuation α < 1 → α ∈ A) :
    ∑ α ∈ A, G.rootMultiplicity α = (G.roots.filter (fun α => U.valuation α < 1)).card := by
  classical
  simp only [← count_roots]
  rw [sum_count_eq_card_filter_mem]
  congr 1
  exact Multiset.filter_congr fun α hα => ⟨fun h => hA α h, fun h => hr α hα h⟩
end OrderSums
end PadicSections.G.LocalCurveModels
