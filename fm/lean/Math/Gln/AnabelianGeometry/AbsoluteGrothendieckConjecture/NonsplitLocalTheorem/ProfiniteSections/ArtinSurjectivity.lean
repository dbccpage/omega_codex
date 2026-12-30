import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.ArtinFiniteSets

namespace AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
open Set

theorem exists_eq_aut_of_fixes_fixedField {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Field L] (Φ : G →* RingAut L) (hΦ : ∀ z : L, IsOpen {e : G | Φ e z = z}) (T : RingAut L)
    (hT : ∀ z : L, (∀ e : G, Φ e z = z) → T z = z) : ∃ e : G, Φ e = T := by
  classical
  have hcl : ∀ z : L, IsClosed {e : G | Φ e z = T z} := by
    intro z
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.2 fun e he => ⟨(fun x => e⁻¹ * x) ⁻¹' {x | Φ x z = z}, ?_,
      (hΦ z).preimage (continuous_const.mul continuous_id), ?_⟩
    · intro x hx hxT
      apply he
      have hx' : Φ (e⁻¹ * x) z = z := hx
      have hxT' : Φ x z = T z := hxT
      show Φ e z = T z
      calc Φ e z = Φ e (Φ (e⁻¹ * x) z) := by rw [hx']
        _ = Φ x z := by rw [← ringAut_action_mul_apply, mul_inv_cancel_left]
        _ = T z := hxT'
    · show Φ (e⁻¹ * e) z = z
      rw [inv_mul_cancel, ringAut_action_one_apply]
  obtain ⟨e, -, he⟩ := isCompact_univ.inter_iInter_nonempty (fun z => {e : G | Φ e z = T z}) hcl
    (fun u => by
      obtain ⟨e, he⟩ := exists_eqOn_finset_of_fixes_fixedField Φ hΦ T hT u
      exact ⟨e, mem_univ _, mem_iInter₂.2 fun z hz => he z hz⟩)
  exact ⟨e, RingEquiv.ext fun z => mem_iInter.1 he z⟩

end AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
