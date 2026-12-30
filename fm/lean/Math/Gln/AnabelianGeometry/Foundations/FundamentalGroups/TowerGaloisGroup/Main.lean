import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.ElementExponent

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_l_pow_fixes_finset_tower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (t : Finset (twT k L A l S)) :
    ∃ b : ℕ, ∀ g : towerGaloisGroup₂ k L A l S, ∀ x ∈ t, (g ^ (l ^ b)) x = x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert y t _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := exists_l_pow_fixes_elem k L A l S y
    refine ⟨max b c, fun g x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact pow_apply_eq_self_of_dvd g x _ _ (pow_dvd_pow l (le_max_right b c)) (hc g)
    · exact pow_apply_eq_self_of_dvd g x _ _ (pow_dvd_pow l (le_max_left b c)) (hb g x hx)

theorem towerGroup_open_normal_index_eq_pow (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (hl : l.Prime) (N : Subgroup (towerGaloisGroup₂ k L A l S))
    (hNn : N.Normal) (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S))) : ∃ a : ℕ, N.index = l ^ a := by
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have : Fact l.Prime := ⟨hl⟩
  let H : ClosedSubgroup (towerGaloisGroup₂ k L A l S) := ⟨N, N.isClosed_of_isOpen hN⟩
  let F := IntermediateField.fixedField N
  have hfix : F.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField H
  have : FiniteDimensional L F :=
    (InfiniteGalois.isOpen_iff_finite F).1 (by rw [hfix]; exact hN)
  have hFG : F.FG := IntermediateField.fg_of_fg_toSubalgebra F
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite L F))))
  obtain ⟨t, ht⟩ := hFG
  obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_tower k L A l S t
  have hP : IsPGroup l (towerGaloisGroup₂ k L A l S ⧸ N) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine ⟨b, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← hfix,
        IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      rw [← ht] at hy
      exact algEquiv_apply_eq_of_mem_adjoin_fixed _ _ (fun x hx => hb g x hx) y hy
  have : Finite (towerGaloisGroup₂ k L A l S ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  exact (IsPGroup.iff_card.1 hP)

theorem galois_towerGroup_isProL : GaloisTowerGroupIsProL := by
  intro k L A _ _ _ _ _ l S hB
  exact ⟨isGalois_proLTower k L A l S, (compact_totallyDisconnected_towerGroup k L A l S).1, (compact_totallyDisconnected_towerGroup k L A l S).2,
    fun N hNn hN => towerGroup_open_normal_index_eq_pow k L A l S hB.2.2.2.2.1 N hNn hN⟩

end G
end PadicSections

end
