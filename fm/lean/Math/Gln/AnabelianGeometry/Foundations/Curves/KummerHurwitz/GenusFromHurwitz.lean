import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.FibreCard
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.HurwitzGenus

namespace PadicSections
namespace G

open B

theorem kummerCoverHurwitzFormula_of_kummerCoverHurwitz (hH : KummerCoverHurwitz) : KummerCoverHurwitzFormula := by
  classical
  intro k F _ _ _ S g l hyp hlp f hfU hfP D hD E _ _ _ _ y hy hadj
  obtain ⟨hk, hF, hg, -, hlk⟩ := hyp
  have hf := pow_ne_of_not_mem_powers hlp.pos f hfP
  have hE := isFunField_of_adjoin_simple_eq_top y (isIntegral_of_pow_prime_eq_algebraMap hlp hy) hadj hF
  obtain ⟨-, hrk⟩ := finrank_eq_prime_of_adjoin_root hlp hf hy hadj
  obtain ⟨-, hUF, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hoff : ∀ V, V ∉ S → (l : ℤ) ∣ D V := by
    obtain ⟨D', hD', hn⟩ := hfU
    rw [isDivOf_unique_of_isUnif hUF hD hD'] at *
    exact hn
  set s := D.support.filter (fun V => ¬ (l : ℤ) ∣ D V) with hs_def
  have hs : ∀ P, P ∈ s ↔ ¬ (l : ℤ) ∣ D P := by
    intro P
    rw [hs_def, Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨fun h => h.2, fun h => ⟨fun h0 => h (h0 ▸ dvd_zero _), h⟩⟩
  have hSs : S.filter (fun V => ¬ (l : ℤ) ∣ D V) = s := by
    ext V
    rw [Finset.mem_filter, hs]
    exact ⟨fun h => h.2, fun h => ⟨by by_contra hV; exact h (hoff V hV), h⟩⟩
  refine ⟨hE, ?_, ?_⟩
  · intro gE hgE
    obtain ⟨g', hg', he⟩ := hH k F E l y f D hk hlp hlk hy hD hadj hrk hF hE g s hg hs
    rw [PadicSections.H.isGenus_unique₁₂ hgE hg', hSs]
    linarith
  · set TV := KummerPlacesAbove hF hE hlp hlk hf hy hadj hD
    have hset : {W : HPlace k E | twOverS k F S E W.1} = ↑(S.biUnion TV) := by
      ext W
      simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
        exists_prop, twOverS]
      exact ⟨fun ⟨V, hV, h⟩ => ⟨V, hV, (mem_kummerPlacesAbove_iff_liesOver hF hE hlp hlk hf hy hadj hD V W).2 h⟩,
        fun ⟨V, hV, h⟩ => ⟨V, hV, (mem_kummerPlacesAbove_iff_liesOver hF hE hlp hlk hf hy hadj hD V W).1 h⟩⟩
    have hdisj : (S : Set (HPlace k F)).PairwiseDisjoint TV := by
      intro V _ V' _ hne
      refine Finset.disjoint_left.2 fun W hW hW' => hne ?_
      exact placeLiesOver_unique_below (kummerPlacesAbove_over hF hE hlp hlk hf hy hadj hD V W hW)
        (kummerPlacesAbove_over hF hE hlp hlk hf hy hadj hD V' W hW')
    rw [hset, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun V _ => card_kummerPlacesAbove hF hE hlp hlk hf hy hadj hD V,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hc := Finset.card_filter_add_card_filter_not (s := S) (fun V => (l : ℤ) ∣ D V)
    push_cast
    rw [← hc]
    push_cast
    ring

end G
end PadicSections
