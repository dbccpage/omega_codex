import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Statements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem mem_valuationSubring_of_isIntegral_adjoin {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (x w : L)
    (hx : IsIntegral (Algebra.adjoin k₁ {w}) x) (V : ValuationSubring L)
    (hV : Set.range (algebraMap k₁ L) ⊆ V) (hw : w ∈ V) : x ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring L := inferInstanceAs (IsIntegrallyClosedIn V L)
  have hle := (Subring.integralClosure_le_iff (R := Algebra.adjoin k₁ {w}) (T := V.toSubring)).mpr
    (by
      rintro ⟨r, hr⟩
      show r ∈ V
      induction hr using Algebra.adjoin_induction with
      | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact hw
      | algebraMap c => exact hV ⟨c, rfl⟩
      | add a b _ _ ha hb => exact V.add_mem _ _ ha hb
      | mul a b _ _ ha hb => exact V.mul_mem _ _ ha hb)
  exact hle hx

theorem GrdNineCConst_int {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (x : L)
    (h : ∀ V : ValuationSubring L, Set.range (algebraMap k₁ L) ⊆ V → x ∈ V) :
    IsIntegral k₁ x := by
  have hmem : x ∈ (⨅ V : {V : ValuationSubring L // Set.range (algebraMap k₁ L) ⊆ V.toSubring},
      V.1.toSubring) := by
    rw [Subring.mem_iInf]; intro V; exact h V.1 V.2
  rw [iInf_valuationSubring_superset] at hmem
  have hi : IsIntegral (Subring.closure (Set.range (algebraMap k₁ L))) x := hmem
  obtain ⟨p, hm, hp⟩ := hi
  have hl : p.map (Subring.closure (Set.range (algebraMap k₁ L))).subtype ∈ lifts (algebraMap k₁ L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    have e : ((Subring.closure (Set.range (algebraMap k₁ L))) : Set L) = Set.range (algebraMap k₁ L) := by
      rw [← RingHom.coe_range, Subring.closure_eq]
    have h2 : ((p.coeff n : L)) ∈ ((Subring.closure (Set.range (algebraMap k₁ L))) : Set L) := (p.coeff n).2
    rw [e] at h2
    exact h2
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl (hm.map _)
  refine ⟨q, hqm, ?_⟩
  rw [eval₂_eq_eval_map, hq, ← eval₂_eq_eval_map]
  exact hp

theorem GrdNineCConst_holds : IntegralAtBothChartsConstant := by
  intro k₁ L _ _ _ p z hS x hx hx'
  have hV : ∀ V : ValuationSubring L, Set.range (algebraMap k₁ L) ⊆ V → x ∈ V := by
    intro V hV
    rcases V.mem_or_inv_mem z with hz | hz
    · exact mem_valuationSubring_of_isIntegral_adjoin x z hx V hV hz
    · exact mem_valuationSubring_of_isIntegral_adjoin x z⁻¹ hx' V hV hz
  have hint := GrdNineCConst_int x hV
  have := hS.1
  exact minpoly.mem_range_of_degree_eq_one k₁ x
    (IsAlgClosed.degree_eq_one_of_irreducible k₁ (minpoly.irreducible hint))

end G
end PadicSections
