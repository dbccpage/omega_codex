import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.LayerExponent

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_l_pow_fixes_finset_index_fields (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (s : Finset (proLTowerIndex k L A l S)) :
    ∃ b : ℕ, ∀ i ∈ s, ∀ g : towerGaloisGroup₂ k L A l S, ∀ x : twT k L A l S, (x : A) ∈ i.1 →
      (g ^ (l ^ b)) x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := exists_l_pow_fixes_index_field k L A l S j
    refine ⟨max b c, fun i hi g x hx => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact pow_apply_eq_self_of_dvd g x _ _ (pow_dvd_pow l (le_max_right b c)) (hc g x hx)
    · exact pow_apply_eq_self_of_dvd g x _ _ (pow_dvd_pow l (le_max_left b c)) (hb i hi g x hx)

theorem exists_l_pow_fixes_elem (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (x : twT k L A l S) :
    ∃ b : ℕ, ∀ g : towerGaloisGroup₂ k L A l S, (g ^ (l ^ b)) x = x := by
  have hx : (x : A) ∈ ⨆ E : proLTowerIndex k L A l S, E.1 := x.2
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup hx
  obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_index_fields k L A l S s
  refine ⟨b, fun g => ?_⟩
  set h := g ^ (l ^ b)
  let F := (IntermediateField.fixedField (Subgroup.zpowers h)).map (twT k L A l S).val
  have hle : (⨆ i ∈ s, i.1) ≤ F := by
    refine iSup₂_le fun i hi y hy => ?_
    have hyT : y ∈ twT k L A l S := le_iSup (fun E : proLTowerIndex k L A l S => E.1) i hy
    refine ⟨⟨y, hyT⟩, ?_, rfl⟩
    exact (IntermediateField.mem_fixedField_iff _ _).2
      (algEquiv_zpowers_apply_eq_of_fixed h _ (hb i hi g ⟨y, hyT⟩ hy))
  obtain ⟨z, hz, hzx⟩ := hle hs
  have hzx' : z = x := Subtype.ext hzx
  subst hzx'
  exact (IntermediateField.mem_fixedField_iff _ _).1 hz h (Subgroup.mem_zpowers h)

end G
end PadicSections

end
