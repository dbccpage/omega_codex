import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.ColumnGroupStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem relationAnnihilator_holds : ColAnn_Cut p := by
  intro F _ _ _ _ _ Ph _ _ _ _ _ g gen pr hcont hR V hV ψ _hψ m ts hts xs hxs φ hφ
  obtain ⟨h1, h2⟩ := hφ
  have hWo : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hV.preimage hcont
  have hWc : IsClosed ((V.comap pr : Subgroup Ph) : Set Ph) :=
    Subgroup.isClosed_of_isOpen _ hWo
  have hone : φ 1 = 0 := by
    have h := h2 1 1
    simp only [mul_one, map_one, Units.val_one, one_mul] at h
    linear_combination -h
  have hinv : ∀ k : V.comap pr, φ k + ((ψ.comp (comapProjection pr V)) k : ℂ_[p]) * φ k⁻¹ = 0 := by
    intro k
    rw [← h2, mul_inv_cancel]
    exact hone
  have hψR : ∀ y : V.comap pr, (y : Ph) ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen →
      ((ψ.comp (comapProjection pr V)) y : ℂ_[p]) = 1 := by
    intro y hy
    have hb : comapProjection pr V y = 1 := Subtype.ext (by show pr (y : Ph) = 1; exact (hR _).2 hy)
    simp [MonoidHom.comp_apply, hb]
  have hxR : ∀ t, ((xs t : V.comap pr) : Ph) ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen := by
    intro t
    rw [hxs t]
    unfold AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure
    apply Subgroup.le_topologicalClosure
    exact Subgroup.Normal.conj_mem (Subgroup.normalClosure_normal) _
      (Subgroup.subset_normalClosure (Set.mem_singleton _)) _
  refine ⟨fun h t => h _ (hxR t), fun h0 r hr => ?_⟩
  let N : Subgroup Ph :=
    { carrier := {y | ∃ hy : y ∈ V.comap pr, φ ⟨y, hy⟩ = 0}
      mul_mem' := by
        rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
        refine ⟨(V.comap pr).mul_mem ha hb, ?_⟩
        have h3 := h2 ⟨a, ha⟩ ⟨b, hb⟩
        rw [hA, hB, mul_zero, add_zero] at h3
        exact h3
      one_mem' := ⟨(V.comap pr).one_mem, hone⟩
      inv_mem' := by
        rintro a ⟨ha, hA⟩
        refine ⟨(V.comap pr).inv_mem ha, ?_⟩
        have h3 := hinv ⟨a, ha⟩
        rw [hA, zero_add] at h3
        exact (mul_eq_zero.mp h3).resolve_left (Units.ne_zero _) }
  have hNc : IsClosed (N : Set Ph) := by
    have hφc : IsClosed (φ ⁻¹' {0}) := isClosed_singleton.preimage h1
    have h4 := hWc.isClosedEmbedding_subtypeVal.isClosedMap _ hφc
    convert h4 using 1
    ext y
    constructor
    · rintro ⟨hy, hY⟩
      exact ⟨⟨y, hy⟩, hY, rfl⟩
    · rintro ⟨⟨y', hy'⟩, hY, rfl⟩
      exact ⟨hy', hY⟩
  have hconj : ∀ u : Ph, u * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen * u⁻¹ ∈ N := by
    intro u
    obtain ⟨t, hk⟩ := hts u
    have he : u * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen * u⁻¹ =
        (u * (ts t)⁻¹) * (xs t : Ph) * (u * (ts t)⁻¹)⁻¹ := by
      rw [hxs t]; group
    rw [he]
    let k : V.comap pr := ⟨_, hk⟩
    refine ⟨(k * xs t * k⁻¹).2, ?_⟩
    show φ (k * xs t * k⁻¹) = 0
    rw [h2 (k * xs t) k⁻¹, h2 k (xs t), h0 t, map_mul, Units.val_mul, hψR _ (hxR t)]
    linear_combination hinv k
  have hNC : Subgroup.normalClosure ({AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen} : Set Ph) ≤ N := by
    show Subgroup.closure _ ≤ N
    rw [Subgroup.closure_le]
    intro y hy
    rw [Group.mem_conjugatesOfSet_iff] at hy
    obtain ⟨b, hb, hc⟩ := hy
    rw [Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨c, hc⟩ := isConj_iff.mp hc
    rw [← hc]
    exact hconj c
  have hRN : AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen ≤ N := Subgroup.topologicalClosure_minimal _ hNC hNc
  obtain ⟨hy, hY⟩ := hRN hr
  exact hY

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
