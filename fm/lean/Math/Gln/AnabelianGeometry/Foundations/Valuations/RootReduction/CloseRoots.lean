import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.TaylorExpansion

noncomputable section

namespace PadicSections
namespace G
namespace NearbyMonicRoots

open Polynomial RootReductionIntegrality ValuationTaylorExpansion

variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p] (W : ValuationSubring E)

theorem root_close [IsAlgClosed E] (F G : E[X]) (hF : F.Monic) (hG : G.Monic)
    (hFc : ∀ k, F.coeff k ∈ W) (hGk : ∀ k, IsFrobeniusPowerFixed p (G.coeff k))
    (hFG : ∀ k, W.valuation (G.coeff k - F.coeff k) < 1) {α : E} (hα : F.eval α = 0) :
    ∃ r, IsFrobeniusPowerFixed p r ∧ G.eval r = 0 ∧ W.valuation (α - r) < 1 := by
  classical
  have hαW := root_mem W F hF hFc hα
  have hGW : ∀ k, G.coeff k ∈ W := fun k => k_mem W (hGk k)
  have hv : W.valuation (G.eval α) < 1 := by
    have := cl_eval W G F hGW hFG hαW hαW (by simp)
    rwa [hα, sub_zero] at this
  by_contra hno
  push_neg at hno
  have hG0 : G ≠ 0 := hG.ne_zero
  have e := (IsAlgClosed.splits G).eq_prod_roots_of_monic hG
  have hev : G.eval α = (G.roots.map (fun r => α - r)).prod := by
    conv_lhs => rw [e]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have h1 : W.valuation (G.eval α) = 1 := by
    rw [hev, map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    rw [Function.comp_apply]
    have hr0 : G.eval r = 0 := (Polynomial.mem_roots hG0).1 hr
    have hrk : IsFrobeniusPowerFixed p r := k_root G hG0 hGk hr0
    exact le_antisymm (val_le W _ (sub_mem hαW (k_mem W hrk))) (hno r hrk hr0)
  rw [h1] at hv; exact lt_irrefl _ hv

theorem deriv_close (F G : E[X]) (hFc : ∀ k, F.coeff k ∈ W) (hGk : ∀ k, IsFrobeniusPowerFixed p (G.coeff k))
    (hFG : ∀ k, W.valuation (G.coeff k - F.coeff k) < 1) (k : ℕ) :
    W.valuation ((derivative G).coeff k - (derivative F).coeff k) < 1 := by
  rw [coeff_derivative, coeff_derivative]
  have hn : ((k : E) + 1) ∈ W := by
    have : ((k : E) + 1) = ((k + 1 : ℕ) : E) := by push_cast; ring
    rw [this]; exact natCast_mem W _
  exact cl_mul W (k_mem W (hGk _)) hn (hFG _) (by simp)

theorem inj_near (F G : E[X]) (hF : F.Monic) (hFc : ∀ k, F.coeff k ∈ W)
    (hGk : ∀ k, IsFrobeniusPowerFixed p (G.coeff k)) (hFG : ∀ k, W.valuation (G.coeff k - F.coeff k) < 1)
    {r : E} (hrk : IsFrobeniusPowerFixed p r) (hd : (derivative G).eval r ≠ 0) {α β : E} (hα : F.eval α = 0)
    (hβ : F.eval β = 0) (har : W.valuation (α - r) < 1) (hbr : W.valuation (β - r) < 1) :
    α = β := by
  by_contra hne
  have hαW := root_mem W F hF hFc hα
  have hβW := root_mem W F hF hFc hβ
  have hrW := k_mem W hrk
  obtain ⟨t, htW, ht⟩ := taylor2 W F hFc hαW hβW
  rw [hα, hβ, zero_add] at ht
  have hy : β - α ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have h2 : ((derivative F).eval α + t * (β - α)) * (β - α) = 0 := by linear_combination -ht
  have h3 : (derivative F).eval α = -(t * (β - α)) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h2).resolve_right hy)
  have hba : W.valuation (β - α) < 1 := cl_trans W hbr (cl_symm W har)
  have hvD : W.valuation ((derivative F).eval α) < 1 := by
    rw [h3, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le W t htW)) hba
  have hF'c : ∀ k, (derivative F).coeff k ∈ W := by
    intro k; rw [coeff_derivative]
    refine mul_mem (hFc _) ?_
    have : ((k : E) + 1) = ((k + 1 : ℕ) : E) := by push_cast; ring
    rw [this]; exact natCast_mem W _
  have hG'c : ∀ k, (derivative G).coeff k ∈ W := fun k => k_mem W (k_deriv G hGk k)
  have hc := cl_eval W (derivative G) (derivative F) hG'c (deriv_close W F G hFc hGk hFG)
    hrW hαW (cl_symm W har)
  have hK : IsFrobeniusPowerFixed p ((derivative G).eval r) := k_eval _ (k_deriv G hGk) hrk
  have h1 := k_val W hK hd
  have e : (derivative G).eval r =
      (derivative F).eval α + ((derivative G).eval r - (derivative F).eval α) := by ring
  have : W.valuation ((derivative G).eval r) < 1 := by
    rw [e]; exact lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt hvD hc)
  rw [h1] at this; exact lt_irrefl _ this

theorem sep_of [IsAlgClosed E] (G : E[X]) (hG : G.Monic) (hGk : ∀ k, IsFrobeniusPowerFixed p (G.coeff k))
    (hsim : ∀ r, IsFrobeniusPowerFixed p r → G.eval r = 0 → (derivative G).eval r ≠ 0) : G.Separable := by
  classical
  have hG0 : G ≠ 0 := hG.ne_zero
  rw [← Polynomial.nodup_roots_iff_of_splits hG0 (IsAlgClosed.splits G),
    Multiset.nodup_iff_count_le_one]
  intro a
  rw [Polynomial.count_roots]
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hG0).1 h
  exact hsim a (k_root G hG0 hGk h1) h1 h2

end NearbyMonicRoots
end G
end PadicSections

end
