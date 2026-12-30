import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.UniformizerOrderOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open PadicSections.B PadicSections.V

open Classical in
theorem discUnitReductionVanishing_of_reductionOfUnits (hRU : Api_RedUnit5G.{0}) : DiscUnitReductionVanishing := by
  intro E _ O F _ _ Fb _ _ hE G hND h W u huA huv hreg
  haveI : IsAlgClosed E := hE.1
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := hE.2.2.2.1
  obtain ⟨-, hunifE, hdivE, -, -, hdegE, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifK, -, -, -, -, -⟩ := CBaseT_base (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  obtain ⟨D, hD⟩ := hdivE u hu0
  have hDb := hRU E O F Fb hE inferInstance G hND h u D huA huv hD (fun V _ => hdegE V)
  obtain ⟨τ, hτ⟩ := hunifK W
  have happ := RDiscZeroA_apply G h hdegE D W
  have hnn : ∀ V ∈ D.support, 0 ≤ (if G.RedAt V W then D V else 0) := by
    intro V _
    split_ifs with hVW
    · obtain ⟨τV, hτV⟩ := hunifE V
      exact (RDiscZeroB_mem V hτV hD).1 (hreg V hVW)
    · exact le_rfl
  have hS0 : 0 ≤ G.redDiv2 h D W := by rw [happ]; exact Finset.sum_nonneg hnn
  have hle : ∀ V ∈ D.support, (if G.RedAt V W then D V else 0) ≤ G.redDiv2 h D W := by
    intro V hV; rw [happ]; exact Finset.single_le_sum hnn hV
  refine ⟨(RDiscZeroB_mem W hτ hDb).2 hS0, ?_, ?_⟩
  · rintro ⟨V, hVW, hVu⟩
    obtain ⟨τV, hτV⟩ := hunifE V
    have hpos := (RDiscZeroB_max V hτV hD).1 hVu
    have hV : V ∈ D.support := Finsupp.mem_support_iff.2 (ne_of_gt hpos)
    have h1 := hle V hV
    rw [if_pos hVW] at h1
    exact (RDiscZeroB_max W hτ hDb).2 (lt_of_lt_of_le hpos h1)
  · intro hU
    have hS1 : G.redDiv2 h D W = 1 := RDiscZeroB_one W hτ hDb hU
    have hex : ∃ V ∈ D.support, 0 < (if G.RedAt V W then D V else 0) := by
      by_contra hc
      push_neg at hc
      have : G.redDiv2 h D W ≤ 0 := by rw [happ]; exact Finset.sum_nonpos hc
      omega
    obtain ⟨V, hV, hpos⟩ := hex
    have hVW : G.RedAt V W := by
      by_contra hn
      rw [if_neg hn] at hpos
      exact lt_irrefl _ hpos
    rw [if_pos hVW] at hpos
    have hV1 : D V = 1 := by
      have h1 := hle V hV
      rw [if_pos hVW] at h1
      omega
    obtain ⟨τV, hτV⟩ := hunifE V
    refine ⟨V, hVW, RDiscZeroB_unif V hτV hD hV1, fun V' hV'W hV'u => ?_⟩
    by_contra hne
    obtain ⟨τV', hτV'⟩ := hunifE V'
    have hpos' := (RDiscZeroB_max V' hτV' hD).1 hV'u
    have hV' : V' ∈ D.support := Finsupp.mem_support_iff.2 (ne_of_gt hpos')
    have hsub : ({V, V'} : Finset _) ⊆ D.support := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnn x hx)
    rw [Finset.sum_pair (Ne.symm hne), if_pos hVW, if_pos hV'W, ← happ] at h2
    omega

end K
end G
end PadicSections
