import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.DifferentialNonzero
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

namespace PadicSections
namespace G

open B V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_reduced_principal_divisor_through_place (hF : IsFunField k F) (x : HPlace k F) (Z : HDiv k F) :
    ∃ (h : F) (R : HDiv k F), h ≠ 0 ∧ IsDivOf k F h R ∧ IsReducedDivisor₂ R ∧ R x ≠ 0 ∧
      ∀ V, V ≠ x → Z V ≠ 0 → R V = 0 := by
  classical
  obtain ⟨⟨g, hg⟩, hunif, hdiv, -, hinf, -, -⟩ := CBaseT_base k F hF
  set A := insert x Z.support
  obtain ⟨t, hAt, hcard⟩ := Infinite.exists_superset_card_eq A (A.card + 2 * g) (by omega)
  set S := insert x (t \ A) with hSdef
  have hxS : x ∈ S := Finset.mem_insert_self _ _
  have hS : 2 * g ≤ S.card := by
    have h1 : (t \ A).card = 2 * g := by rw [Finset.card_sdiff_of_subset hAt]; omega
    have h2 : (t \ A).card ≤ S.card := Finset.card_le_card (Finset.subset_insert x (t \ A))
    omega
  have hSZ : ∀ V ∈ S, V ≠ x → Z V = 0 := by
    intro V hV hne
    rcases Finset.mem_insert.1 hV with e | hV'
    · exact absurd e hne
    · have := (Finset.mem_sdiff.1 hV').2
      by_contra hz
      exact this (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 hz))
  obtain ⟨h0, hin, hout⟩ := exists_inL_not_inL_sub_single hF g hg S hS
  have h00 : h0 ≠ 0 := by
    rintro rfl
    exact hout x hxS fun V t _ => by rw [map_zero]; exact zero_le
  obtain ⟨H, hH⟩ := hdiv h0 h00
  obtain ⟨hpole, hreg⟩ := divisor_eq_neg_one_on_and_nonneg_off hunif hH hin hout
  have hdh := kaehlerDifferential_ne_zero_of_simple_pole hF hH (hpole x hxS)
  obtain ⟨T0, hT0⟩ := exists_finset_divisor_sub_const_le_one hF h0 hdh
  set T := T0 ∪ Z.support
  set Bs : Set k := {c | ∃ V ∈ T, V.1.valuation (h0 - algebraMap k F c) < 1}
  have hBf : Bs.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet
      fun V _ => (subsingleton_valuation_sub_const_lt_one V h0).finite) ?_
    rintro c ⟨V, hV, hc⟩
    exact Set.mem_biUnion hV hc
  obtain ⟨c, hc⟩ := hBf.infinite_compl.nonempty
  have hdd : KaehlerDifferential.D k F (h0 - algebraMap k F c) = KaehlerDifferential.D k F h0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hf0 : h0 - algebraMap k F c ≠ 0 := by
    intro e
    rw [e, map_zero] at hdd
    exact hdh hdd.symm
  obtain ⟨R, hR⟩ := hdiv _ hf0
  have hshift : ∀ V, (H V < 0 → R V = H V) ∧ (0 ≤ H V → 0 ≤ R V) := by
    intro V
    obtain ⟨s, hs⟩ := hunif V
    obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF V s hs
    exact divisor_sub_const_of_neg_and_nonneg hφ hH c hR
  have hRS : ∀ P ∈ S, R P = -1 := fun P hP => by
    rw [(hshift P).1 (by rw [hpole P hP]; omega), hpole P hP]
  have hR0 : ∀ V, V ∉ S → 0 ≤ R V := fun V hV => (hshift V).2 (hreg V hV)
  have hRT : ∀ V ∈ T, R V ≤ 0 := by
    intro V hV
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := hunif V
    have e := hR V s hs
    have h1 : V.1.valuation (h0 - algebraMap k F c) ≤ V.1.valuation s ^ (1 : ℤ) := by
      rw [e]; exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V hs) hs.1).2 (by omega)
    rw [zpow_one] at h1
    exact hc ⟨V, hV, lt_of_le_of_lt h1 hs.1⟩
  have hR1 : ∀ V, V ∉ S → R V = 0 ∨ R V = 1 := by
    intro V hV
    have a := hR0 V hV
    by_cases hVT : V ∈ T0
    · have := hRT V (Finset.mem_union_left _ hVT); omega
    · have := hT0 V hVT c R hR; omega
  refine ⟨_, R, hf0, hR, fun V => ?_, by rw [hRS x hxS]; omega, fun V hne hz => ?_⟩
  · by_cases hV : V ∈ S
    · exact Or.inr (Or.inl (hRS V hV))
    · rcases hR1 V hV with e | e
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
  · have hVS : V ∉ S := fun hV => hz (hSZ V hV hne)
    have := hRT V (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hz))
    have := hR0 V hVS
    omega

end G
end PadicSections
