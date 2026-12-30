import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.IdealPowerInclusion
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
open MonoidAlgebra
noncomputable section

variable {F : Type} [Group F]

theorem exists_augmentationSpan_top_pow_le_of_index (p : ℕ) [Fact p.Prime] (V : Subgroup F) [V.Normal] (e : ℕ) (hidx : V.index = p ^ e) :
    ∃ E : ℕ, 0 < E ∧ augmentationSpan (⊤ : Subgroup F) 1 ^ E ≤ augmentationSpan V 1 ⊔ powMultiples p 1 := by
  classical
  have hcard : Nat.card (F ⧸ V) = p ^ e := hidx
  have : Finite (F ⧸ V) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hP : IsPGroup p (F ⧸ V) := IsPGroup.of_card hcard
  have : Group.IsNilpotent (F ⧸ V) := hP.isNilpotent
  obtain ⟨n0, hn0⟩ := Group.IsSolvable.solvable (G := F ⧸ V)
  let W : ℕ → Subgroup F := fun i => (derivedSeries (F ⧸ V) i).comap (QuotientGroup.mk' V)
  have hVW : ∀ i, V ≤ W i := by
    intro i x hx
    show (QuotientGroup.mk' V x) ∈ derivedSeries (F ⧸ V) i
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact one_mem _
  let eqv := Finite.equivFin (F ⧸ V)
  have key : ∀ i, ∃ E : ℕ, 0 < E ∧ augmentationSpan (⊤ : Subgroup F) 1 ^ E ≤ augmentationSpan (W i) 1 ⊔ powMultiples p 1 := by
    intro i
    induction i with
    | zero =>
      refine ⟨1, one_pos, ?_⟩
      rw [pow_one]; refine (augmentationSpan_mono ?_ 1).trans le_sup_left
      intro x _; show (QuotientGroup.mk' V x) ∈ derivedSeries (F ⧸ V) 0
      rw [derivedSeries_zero]; exact Subgroup.mem_top _
    | succ i ih =>
      obtain ⟨E, hE, hle⟩ := ih
      have : (W i).Normal := Subgroup.Normal.comap (derivedSeries_normal _ i) _
      have : (W (i + 1)).Normal := Subgroup.Normal.comap (derivedSeries_normal _ (i + 1)) _
      let s : Fin (Nat.card (F ⧸ V)) → F := fun k =>
        if (eqv.symm k).out ∈ W i then (eqv.symm k).out else 1
      have hs : ∀ k, s k ∈ W i := by
        intro k; simp only [s]; split_ifs with hk
        · exact hk
        · exact one_mem _
      have hV : W i ≤ Subgroup.closure (Set.range s) ⊔ W (i + 1) := by
        intro w hw
        set q : F ⧸ V := (w : F ⧸ V)
        have h1 : q.out⁻¹ * w ∈ V := QuotientGroup.eq.mp (by rw [QuotientGroup.out_eq'])
        have h2 : q.out ∈ W i := by
          have : q.out = w * (q.out⁻¹ * w)⁻¹ := by group
          rw [this]; exact mul_mem hw (inv_mem (hVW i h1))
        have h3 : s (eqv q) = q.out := by simp [s, h2]
        have : w = s (eqv q) * (q.out⁻¹ * w) := by rw [h3]; group
        rw [this]
        exact Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨_, rfl⟩) (hVW (i + 1) h1)
      have hc : ∀ u ∈ W i, ∀ v ∈ W i, u * v * u⁻¹ * v⁻¹ ∈ W (i + 1) := by
        intro u hu v hv
        have := Subgroup.commutator_mem_commutator
          (show QuotientGroup.mk' V u ∈ derivedSeries (F ⧸ V) i from hu)
          (show QuotientGroup.mk' V v ∈ derivedSeries (F ⧸ V) i from hv)
        rw [commutatorElement_def] at this
        show QuotientGroup.mk' V (u * v * u⁻¹ * v⁻¹) ∈ derivedSeries (F ⧸ V) (i + 1)
        rw [derivedSeries_succ]; simpa using this
      have hpw : ∀ v ∈ W i, v ^ p ^ e ∈ W (i + 1) := by
        intro v _
        show QuotientGroup.mk' V (v ^ p ^ e) ∈ derivedSeries (F ⧸ V) (i + 1)
        rw [map_pow, ← hcard, pow_card_eq_one']; exact one_mem _
      refine ⟨E * (Nat.card (F ⧸ V) * p ^ e + 1), by positivity, ?_⟩
      rw [pow_mul]
      exact (pow_le_pow_left' hle _).trans
        (augmentationSpan_sup_powMultiples_pow_le p (W (i + 1)) (W i) _ e s hs hV hc hpw _ le_rfl)
  obtain ⟨E, hE, hle⟩ := key n0
  refine ⟨E, hE, hle.trans (sup_le_sup_right (augmentationSpan_mono ?_ 1) _)⟩
  intro x hx
  have : QuotientGroup.mk' V x ∈ derivedSeries (F ⧸ V) n0 := hx
  rw [hn0, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
  exact this

end
end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
