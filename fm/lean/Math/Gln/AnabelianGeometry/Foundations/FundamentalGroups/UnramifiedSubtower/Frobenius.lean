import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.RestrictionStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedSubtower.Stability
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedSubtower.Membership
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedSubtower.Restriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.FiniteOrbits

noncomputable section

namespace PadicSections
namespace G

open B

theorem frobenius_restricts_to_unramified_tower (hRes : RestrictionToUnramifiedTower) (hGal : GaloisTowerGroupIsProL) : FrobeniusRestrictsToUnramifiedTower := by
  intro k L A _ _ _ _ _ l S hb H hH Q ph hph hstab
  letI := layerConstantAlgebra H
  letI := layerAmbientAlgebra H
  haveI : IsGalois L (twT k L A l S) := (hGal k L A l S hb).1
  obtain ⟨-, -, hinc, -⟩ := hRes k L A l S hb H hH
  have hQ : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · exfalso
      have e := hph.2.2.2.1 0
      rw [h0, pow_zero, map_zero, map_zero, map_zero] at e
      exact zero_ne_one e
    · exact h0
  have hk1 : ∀ c : k, ∃ c' : k, ph (algebraMap L _ (algebraMap k L c)) =
      algebraMap L (twT k L A l S) (algebraMap k L c') :=
    fun c => ⟨c ^ Q, by rw [hph.2.2.2.1 c, map_pow, map_pow]⟩
  have hk2 : ∀ c : k, ∃ c' : k, ph.symm (algebraMap L _ (algebraMap k L c)) =
      algebraMap L (twT k L A l S) (algebraMap k L c') := by
    intro c
    haveI : IsAlgClosed k := hb.1
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
    refine ⟨d, ?_⟩
    rw [RingEquiv.symm_apply_eq, hph.2.2.2.1 d, ← map_pow, ← map_pow, hd]
  have hW1 : ∀ W : ValuationSubring (twT k L A l S), twOverSet k L S _ W →
      twOverSet k L S _ (W.comap ph.toRingHom) := fun W h => (hph.2.2.2.2.2 W).mp h
  have hW2 : ∀ W : ValuationSubring (twT k L A l S), twOverSet k L S _ W →
      twOverSet k L S _ (W.comap ph.symm.toRingHom) := by
    intro W h
    refine (hph.2.2.2.2.2 (W.comap ph.symm.toRingHom)).mpr ?_
    have e : (W.comap ph.symm.toRingHom).comap ph.toRingHom = W := by
      ext x
      simp [ValuationSubring.mem_comap]
    rw [e]; exact h
  have hL2 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y := hph.2.2.1
  have hst1 : ∀ y, y ∈ IntermediateField.fixedField H → ph y ∈ IntermediateField.fixedField H :=
    fun y hy => (hstab y).mp hy
  have hst2 : ∀ y, y ∈ IntermediateField.fixedField H →
      ph.symm y ∈ IntermediateField.fixedField H := by
    intro y hy
    refine (hstab (ph.symm y)).mpr ?_
    rw [RingEquiv.apply_symm_apply]; exact hy
  have mem1 : ∀ (y : A) (hy : y ∈ twT k (towerLayerField H) A l ∅),
      ((ph ⟨y, hinc y hy⟩ : twT k L A l S) : A) ∈ twT k (towerLayerField H) A l ∅ := fun y hy =>
    (mem_unramifiedTower_iff_inertia_fixes hRes hb H hH _).mpr (inertia_inf_fixes_ringEquiv_image H hH ph hph.2.1 hk1 hW1 hst1 _
      ((mem_unramifiedTower_iff_inertia_fixes hRes hb H hH ⟨y, hinc y hy⟩).mp hy))
  have mem2 : ∀ (y : A) (hy : y ∈ twT k (towerLayerField H) A l ∅),
      ((ph.symm ⟨y, hinc y hy⟩ : twT k L A l S) : A) ∈ twT k (towerLayerField H) A l ∅ := fun y hy =>
    (mem_unramifiedTower_iff_inertia_fixes hRes hb H hH _).mpr (inertia_inf_fixes_ringEquiv_image H hH ph.symm hL2 hk2 hW2 hst2 _
      ((mem_unramifiedTower_iff_inertia_fixes hRes hb H hH ⟨y, hinc y hy⟩).mp hy))
  set phH := restrictRingEquivSubfield hinc ph mem1 mem2 with hphH
  refine ⟨phH, ⟨hph.1, ?_, ?_, ?_, ?_, ?_⟩, fun y h1 h2 => rfl⟩
  · intro x
    exact ⟨⟨ph x.1, hst1 x.1 x.2⟩, rfl⟩
  · intro x
    exact ⟨⟨ph.symm x.1, hst2 x.1 x.2⟩, rfl⟩
  · intro c
    apply Subtype.ext
    have e := congrArg Subtype.val (hph.2.2.2.1 c)
    rw [SubmonoidClass.coe_pow] at e ⊢
    exact e
  · intro x
    set b : twT k L A l S := x.1 with hb'
    have hfin := ptDeepOrb_alg (L := L) ph hph.2.2.2.2.1 b (Algebra.IsAlgebraic.isAlgebraic b)
    have key : ∀ (m : ℕ) (z : twT k (towerLayerField H) A l ∅), ((phH^[m] z : twT k (towerLayerField H) A l ∅) : A) =
        (((ph ^ m) ⟨z, hinc z z.2⟩ : twT k L A l S) : A) := by
      intro m
      induction m with
      | zero => intro z; rfl
      | succ m ih =>
        intro z
        rw [Function.iterate_succ_apply', pow_succ']
        have e : (⟨((phH^[m] z : twT k (towerLayerField H) A l ∅) : A), hinc _ (phH^[m] z).2⟩ :
            twT k L A l S) = (ph ^ m) ⟨z, hinc z z.2⟩ := Subtype.ext (ih z)
        calc ((phH (phH^[m] z) : twT k (towerLayerField H) A l ∅) : A)
            = ((ph ⟨((phH^[m] z : twT k (towerLayerField H) A l ∅) : A), hinc _ (phH^[m] z).2⟩ :
              twT k L A l S) : A) := rfl
          _ = (((ph * ph ^ m) ⟨z, hinc z z.2⟩ : twT k L A l S) : A) := by rw [e]; rfl
    have hR := (hfin.image (fun z : twT k L A l S => (z : A))).preimage
      (Subtype.val_injective.injOn (f := fun z : twT k (towerLayerField H) A l ∅ => (z : A)))
    refine hR.subset ?_
    rintro y ⟨m, hm⟩
    subst hm
    refine ⟨(ph ^ (m : ℤ)) b, ⟨m, rfl⟩, ?_⟩
    rw [zpow_natCast]
    beta_reduce
    refine Eq.symm ((key m _).trans ?_)
    rfl
  · intro W
    constructor <;> rintro ⟨V, hV, -⟩ <;> exact hV.elim

end G
end PadicSections

end
