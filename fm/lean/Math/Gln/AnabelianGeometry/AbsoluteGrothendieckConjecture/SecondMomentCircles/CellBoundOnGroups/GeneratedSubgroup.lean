import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.FromCellBound

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Chart
variable {F : Type} [Group F] [TopologicalSpace F] {Q : Dist p F} {V : Subgroup F} {h : ℕ}
  {π : F → Lat p (Fin h)} {μ : Dist p (Lat p (Fin h))}

theorem abelianisationChart_one (hc : IsAbelianisationChart p Q V h π μ) : π 1 = 0 := by
  have := hc.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  have h2 : π 1 + π 1 - π 1 = π 1 - π 1 := by rw [← this]
  simpa using h2

theorem abelianisationChart_inv (hc : IsAbelianisationChart p Q V h π μ) {x : F} (hx : x ∈ V) : π x⁻¹ = -π x := by
  have := hc.1 x hx x⁻¹ (V.inv_mem hx)
  rw [mul_inv_cancel, abelianisationChart_one p hc] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem abelianisationChart_pow (hc : IsAbelianisationChart p Q V h π μ) {x : F} (hx : x ∈ V) :
    ∀ n : ℕ, π (x ^ n) = (n : ℤ_[p]) • π x
  | 0 => by simp [abelianisationChart_one p hc]
  | n + 1 => by
    rw [pow_succ, hc.1 _ (V.pow_mem hx n) x hx, abelianisationChart_pow hc hx n]
    push_cast; rw [add_smul, one_smul]

theorem norm_sub_appr_le_invPrimePow (β : ℤ_[p]) (k : ℕ) : ‖β - (PadicInt.appr β k : ℤ_[p])‖ ≤ InvPrimePow₂ p k :=
  ((β - _).norm_le_pow_iff_mem_span_pow k).mpr (PadicInt.appr_spec k β)

theorem mem_closure_singleton_union_iff_chart (hc : IsAbelianisationChart p Q V h π μ) (k : ℕ) {y : F} (hy : y ∈ V) (x : F) :
    x ∈ Subgroup.closure ({y} ∪ NN p k V) ↔
      x ∈ V ∧ ∃ β : ℤ_[p], ∀ i, ‖π x i - β * π y i‖ ≤ InvPrimePow₂ p k := by
  have hNN := hc.2.2.2.2.1
  constructor
  · intro hx
    let H : Subgroup F :=
      { carrier := {x | x ∈ V ∧ ∃ β : ℤ_[p], ∀ i, ‖π x i - β * π y i‖ ≤ InvPrimePow₂ p k}
        one_mem' := ⟨V.one_mem, 0, fun i => by
          simp [abelianisationChart_one p hc]⟩
        mul_mem' := by
          rintro a b ⟨ha, β, hβ⟩ ⟨hb, β', hβ'⟩
          refine ⟨V.mul_mem ha hb, β + β', fun i => ?_⟩
          rw [hc.1 a ha b hb, Pi.add_apply]
          have e : π a i + π b i - (β + β') * π y i =
              (π a i - β * π y i) + (π b i - β' * π y i) := by ring
          rw [e]
          exact (PadicInt.nonarchimedean _ _).trans (max_le (hβ i) (hβ' i))
        inv_mem' := by
          rintro a ⟨ha, β, hβ⟩
          refine ⟨V.inv_mem ha, -β, fun i => ?_⟩
          rw [abelianisationChart_inv p hc ha, Pi.neg_apply]
          have e : -π a i - -β * π y i = -(π a i - β * π y i) := by ring
          rw [e, norm_neg]; exact hβ i }
    have hle : Subgroup.closure ({y} ∪ NN p k V) ≤ H := by
      rw [Subgroup.closure_le]
      rintro a (ha | ha)
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨hy, 1, fun i => by simp⟩
      · obtain ⟨haV, ha2⟩ := (hNN k a).1 ha
        exact ⟨haV, 0, fun i => by simpa using ha2 i⟩
    exact hle hx
  · rintro ⟨hx, β, hβ⟩
    set b := PadicInt.appr β k
    have hyb : y ^ b ∈ Subgroup.closure ({y} ∪ NN p k V) :=
      (Subgroup.closure ({y} ∪ NN p k V)).pow_mem (Subgroup.subset_closure (Or.inl rfl)) b
    have hr : (y ^ b)⁻¹ * x ∈ NN p k V := by
      rw [hNN]
      have hybV : y ^ b ∈ V := V.pow_mem hy b
      refine ⟨V.mul_mem (V.inv_mem hybV) hx, fun i => ?_⟩
      rw [abelianisationChart_inv_mul p Q V h π μ hc hybV hx, abelianisationChart_pow p hc hy b, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      have e : π x i - (b : ℤ_[p]) * π y i =
          (π x i - β * π y i) + (β - (b : ℤ_[p])) * π y i := by ring
      rw [e]
      refine (PadicInt.nonarchimedean _ _).trans (max_le (hβ i) ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _) |>.trans
        (norm_sub_appr_le_invPrimePow p β k)
    have := (Subgroup.closure ({y} ∪ NN p k V)).mul_mem hyb (Subgroup.subset_closure (Or.inr hr))
    simpa using this

end Chart

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
