import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {l : F → ℤ_[p]}

theorem exists_continuous_monoidHom_of_isHom_top (hl : IsHom p (⊤ : Subgroup F) l) :
    ∃ L : F →* Multiplicative ℤ_[p], Continuous L ∧ ∀ v : F, L v = Multiplicative.ofAdd (l v) := by
  refine ⟨MonoidHom.mk' (fun v => Multiplicative.ofAdd (l v)) fun a b => ?_, ?_, fun _ => rfl⟩
  · rw [hl.2 a trivial b trivial, ofAdd_add]
  · have h : Continuous l := by
      have := hl.1
      rwa [Subgroup.coe_top, continuousOn_univ] at this
    exact continuous_ofAdd.comp h

theorem isHom_top_apply_eq_of_isConj (hl : IsHom p (⊤ : Subgroup F) l) {y z : F} (h : IsConj y z) : l y = l z := by
  obtain ⟨L, -, hL⟩ := exists_continuous_monoidHom_of_isHom_top hl
  have := isConj_iff_eq.1 (L.map_isConj h)
  rw [hL, hL] at this
  exact Multiplicative.ofAdd.injective this

theorem character_ne_zero_iff_of_mem_procyclic (hP : ProP p F) (hl : IsHom p (⊤ : Subgroup F) l) {ν y : F} (hy : y ∈ Cyc ν) (h1 : y ≠ 1) :
    l ν ≠ 0 ↔ l y ≠ 0 := by
  obtain ⟨L, hLc, hL⟩ := exists_continuous_monoidHom_of_isHom_top hl
  obtain ⟨e, hec, he1, he⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p hP ν
  obtain ⟨u, rfl⟩ := (he y).1 hy
  have hu : Multiplicative.toAdd u ≠ 0 := fun h => h1 (by
    have : u = 1 := Multiplicative.toAdd.injective h
    rw [this, map_one])
  have key : ∀ a : ℤ_[p], l (e (Multiplicative.ofAdd a)) = a * l ν := by
    intro a
    have hc : Continuous l := by
      have := hl.1
      rwa [Subgroup.coe_top, continuousOn_univ] at this
    refine (PadicInt.denseRange_intCast (p := p)).induction_on
      (p := fun a : ℤ_[p] => l (e (Multiplicative.ofAdd a)) = a * l ν) a ?_ fun m => ?_
    · exact isClosed_eq (hc.comp (hec.comp continuous_ofAdd)) (continuous_id.mul continuous_const)
    · have h2 : (Multiplicative.ofAdd (m : ℤ_[p])) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ m := by
        rw [← ofAdd_zsmul, zsmul_one]
      apply Multiplicative.ofAdd.injective
      rw [← hL, h2, map_zpow, map_zpow, he1, hL, ← ofAdd_zsmul, zsmul_eq_mul]
  have h3 := key (Multiplicative.toAdd u)
  rw [ofAdd_toAdd] at h3
  rw [h3, mul_ne_zero_iff]
  exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
