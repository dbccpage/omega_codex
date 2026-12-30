import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Genus
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.PlaceDegree
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.ArtinSchreierNonPrincipal
open PadicSections.B PadicSections.H

theorem artinSchreier_single_sub_single_not_principal (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    [IsDomain (ArtinSchreierRing l k)] (hl2 : l ≠ 2) (P P' : HPlace k (ArtinSchreierFunctionField l k)) (hPP : P ≠ P') (t : ArtinSchreierFunctionField l k)
    (ht : IsUnif P' t) :
    Finsupp.single P 1 - Finsupp.single P' 1 ∉ Prin k (ArtinSchreierFunctionField l k) := by
  rintro ⟨f, hf, hD⟩
  have hl3 : 3 ≤ l := by have := (Fact.out : l.Prime).two_le; omega
  have hff := artinSchreierFunctionField_isFunField l k hl2
  have hg : IsGenus k (ArtinSchreierFunctionField l k) (((l - 1) / 2 : ℕ) : ℤ) := by
    have h := artinSchreier_genus l k hl2
    rwa [show ((l : ℤ) - 1) / 2 = (((l - 1) / 2 : ℕ) : ℤ) by omega] at h
  set D : HDiv k (ArtinSchreierFunctionField l k) := Finsupp.single P' (l : ℤ)
  have hdeg : D.deg = l := by
    simp only [D, HDiv.deg, Finsupp.sum_single_index, zero_mul, artinSchreierPlacesDegreeOne_holds l k hl2 P', Nat.cast_one, mul_one]
  have hrr := PadicSections.K.riemann_roch_large_degree k (ArtinSchreierFunctionField l k) hff _ hg D (by rw [hdeg]; omega)
  haveI := (hg.1 D).1
  have hEP' : (Finsupp.single P 1 - Finsupp.single P' 1 : HDiv k (ArtinSchreierFunctionField l k)) P' = -1 := by
    simp [Finsupp.single_apply, hPP]
  have htr : Transcendental k f := by
    intro halg
    obtain ⟨c, hc⟩ := hff.2.2 f halg
    have h1 := hD P' t ht
    rw [← hc, hEP', zpow_neg_one] at h1
    have hc0 : c ≠ 0 := by rintro rfl; exact hf (by rw [← hc, map_zero])
    have hv1 : P'.1.valuation (algebraMap k _ c) = 1 := by
      apply le_antisymm ((P'.1.valuation_le_one_iff _).2 (P'.2.1 c))
      have := (P'.1.valuation_le_one_iff _).2 (P'.2.1 c⁻¹)
      rw [map_inv₀ (algebraMap k _), map_inv₀] at this
      exact (inv_le_one₀ (by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc0)).1 this
    rw [hv1] at h1
    have h2 : P'.1.valuation t = 1 := by rw [← inv_inj, ← h1, inv_one]
    exact absurd ht.1 (by rw [h2]; exact lt_irrefl 1)
  have hIn : ∀ i ≤ l, InL D (f ^ i) := by
    intro i hi U u hu
    have h1 := hD U u hu
    have hpos : 0 < U.1.valuation u := by rw [zero_lt_iff]; exact Voc_unif_ne_zero U hu
    have h2 : U.1.valuation (f ^ i) = U.1.valuation u ^ ((Finsupp.single P 1 - Finsupp.single P' 1 : HDiv k (ArtinSchreierFunctionField l k)) U * (i : ℤ)) := by
      rw [zpow_mul, zpow_natCast, ← h1]; exact map_pow _ _ _
    rw [h2]
    apply zpow_le_zpow_right_of_le_one₀ hpos hu.1.le
    by_cases hU : U = P'
    · rw [hU, hEP']
      simp only [D, Finsupp.single_eq_same]
      omega
    · have h0 : D U = 0 := by simp [D, Finsupp.single_apply, Ne.symm hU]
      have h01 : 0 ≤ (Finsupp.single P 1 - Finsupp.single P' 1 : HDiv k (ArtinSchreierFunctionField l k)) U := by
        simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hU), sub_zero]
        split_ifs <;> omega
      rw [h0]
      exact le_trans (by omega) (mul_nonneg h01 (Int.natCast_nonneg i))
  let Ψ : degreeLT k (l + 1) →ₗ[k] ArtinSchreierFunctionField l k := (Polynomial.aeval f).toLinearMap.comp (degreeLT k (l + 1)).subtype
  have hinj : Function.Injective Ψ := by
    intro p q hpq
    apply Subtype.ext
    have h0 : aeval f (p.1 - q.1) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hpq
    by_contra hne
    exact htr ⟨_, sub_ne_zero.2 hne, h0⟩
  have hrange : LinearMap.range Ψ ≤ LSp D := by
    rintro _ ⟨p, rfl⟩
    have hp := p.2
    rw [mem_degreeLT] at hp
    have hnd : p.1.natDegree < l + 1 := by
      by_cases h0 : p.1 = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_iff_degree_lt h0).2 (by exact_mod_cast hp)
    show aeval f p.1 ∈ LSp D
    rw [aeval_eq_sum_range' hnd]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact hIn i (by rw [Finset.mem_range] at hi; omega)
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 := Submodule.finrank_mono hrange
  rw [h1, (degreeLTEquiv k (l + 1)).finrank_eq, Module.finrank_fin_fun] at h2
  rw [hdeg] at hrr
  omega
end PadicSections.G.ArtinSchreierPicard.ArtinSchreierNonPrincipal
