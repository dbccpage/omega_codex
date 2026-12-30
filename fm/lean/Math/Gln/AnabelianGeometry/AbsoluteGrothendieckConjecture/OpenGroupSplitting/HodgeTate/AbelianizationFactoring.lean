import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.HomomorphismLinearity

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ}
  {ab : F → Fin h → ℤ_[p]}

theorem ht_bdd [IsTopologicalGroup F] [CompactSpace F] (hV : IsOpen (V : Set F)) {φ : V → ℂ_[p]}
    (hφ : Continuous φ) : ∃ C : ℝ, ∀ v, ‖φ v‖ ≤ C := by
  have : CompactSpace V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen V hV).isCompact
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isCompact_range hφ).isBounded
  exact ⟨C, fun v => hC _ ⟨v, rfl⟩⟩

theorem ht_factor [IsTopologicalGroup F] [CompactSpace F] (hV : IsOpen (V : Set F))
    (hab : ∀ i : Fin h, AbsoluteGrothendieck.SecondMomentDistributions.IsHom p V fun y => ab y i) (hon : ∀ a, ∃ v ∈ V, ab v = a)
    {φ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ) (hker : ∀ v : V, ab (v : F) = 0 → φ v = 0) :
    ∃ l : Fin h → ℂ_[p], ∀ v : V, φ v = ∑ k, l k * (rankOneBaseCp p).ι (ab (v : F) k) := by
  choose sel hsel hsab using hon
  obtain ⟨s, hs⟩ : ∃ s : (Fin h → ℤ_[p]) → V, ∀ b, ab (s b : F) = b :=
    ⟨fun b => ⟨sel b, hsel b⟩, hsab⟩
  have hΦv : ∀ v : V, φ (s (ab (v : F))) = φ v := fun v => ht_wd hab hφ hker (hs _)
  have hadd : ∀ b b', φ (s (b + b')) = φ (s b) + φ (s b') := by
    intro b b'
    rw [← hφ.2]
    refine ht_wd hab hφ hker ?_
    change _ = ab ((s b : F) * (s b' : F))
    rw [ht_ab_mul hab (s b).2 (s b').2, hs, hs, hs]
  obtain ⟨D, hD⟩ : ∃ D : (Fin h → ℤ_[p]) →+ ℂ_[p],
      ∀ b, D b = φ (s b) - ∑ k, (rankOneBaseCp p).ι (b k) * φ (s (Pi.single k 1)) :=
    ⟨AddMonoidHom.mk' (fun b => φ (s b) - ∑ k, (rankOneBaseCp p).ι (b k) * φ (s (Pi.single k 1)))
      (fun b b' => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hadd]
        ring), fun b => rfl⟩
  have hD1 : ∀ j, D (Pi.single j 1) = 0 := by
    intro j
    rw [hD]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, zero_mul])
      (by simp)]
    simp
  obtain ⟨C, hC⟩ := ht_bdd hV hφ.1
  have hDb : ∀ b, ‖D b‖ ≤ C + ∑ k, ‖φ (s (Pi.single k 1))‖ := by
    intro b
    rw [hD]
    refine (norm_sub_le _ _).trans (add_le_add (hC _) ((norm_sum_le _ _).trans ?_))
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht_iota_norm _)
  have hD0 := ht_lin_zero D hD1 _ hDb
  refine ⟨fun k => φ (s (Pi.single k 1)), fun v => ?_⟩
  have := congrArg (fun f => f (ab (v : F))) hD0
  simp only [AddMonoidHom.zero_apply] at this
  rw [hD] at this
  rw [hΦv] at this
  rw [sub_eq_zero.mp this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
