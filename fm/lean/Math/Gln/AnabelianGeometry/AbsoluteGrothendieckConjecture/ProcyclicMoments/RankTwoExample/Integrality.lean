import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.SmallElements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem plane_distribution_translation_invariant (g : MultiplicativePadicPlane p) (f f' : LocallyConstant (MultiplicativePadicPlane p) ℂ_[p]) (h : ∀ x, f' x = f (g * x)) :
    plQ f' = plQ f := by
  refine haarDistribution_invariant (p := p) (ι := Fin 2) _ (preservesCongruences_add_const (Multiplicative.toAdd g)) f f' (fun x => ?_)
  show f' (Multiplicative.ofAdd x) = f (Multiplicative.ofAdd (x + Multiplicative.toAdd g))
  rw [h, ofAdd_add, ofAdd_toAdd, mul_comm]

theorem plane_hasIntegralCharacterTransform (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) : HasIntegralCharacterTransform p plQ V := by
  classical
  intro ψ hψ
  by_cases htriv : ∀ t ∈ V, ψ t = 1
  · have : Finite (MultiplicativePadicPlane p ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
    let _ : Fintype (MultiplicativePadicPlane p ⧸ V) := Fintype.ofFinite _
    have hval : ∀ y, ψ y = if y ∈ V then 1 else 0 := fun y => by
      split_ifs with hy
      · exact htriv y hy
      · exact hψ.1 y hy
    let ψq : MultiplicativePadicPlane p ⧸ V → LocallyConstant (MultiplicativePadicPlane p) ℂ_[p] := fun q =>
      ⟨fun x => ψ (q.out⁻¹ * x),
        ψ.isLocallyConstant.comp_continuous (continuous_const.mul continuous_id)⟩
    have hq : ∀ q, plQ (ψq q) = plQ ψ := fun q => plane_distribution_translation_invariant q.out⁻¹ ψ (ψq q) (fun x => rfl)
    have hsum : ∑ q, ψq q = 1 := by
      ext x
      rw [locallyConstant_sum_apply, LocallyConstant.one_apply]
      have e : ∀ q : MultiplicativePadicPlane p ⧸ V, ψq q x = if q = (x : MultiplicativePadicPlane p ⧸ V) then 1 else 0 := by
        intro q
        show ψ (q.out⁻¹ * x) = _
        have hiff : q.out⁻¹ * x ∈ V ↔ q = (x : MultiplicativePadicPlane p ⧸ V) := by
          rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        rw [hval]
        by_cases hq : q = (x : MultiplicativePadicPlane p ⧸ V)
        · rw [if_pos (hiff.2 hq), if_pos hq]
        · rw [if_neg (fun h => hq (hiff.1 h)), if_neg hq]
      simp_rw [e]
      rw [Finset.sum_ite_eq']
      simp
    have hone : plQ (1 : LocallyConstant (MultiplicativePadicPlane p) ℂ_[p]) = 1 := haarDistribution_one
    have h1 := congrArg plQ hsum
    rw [map_sum, hone] at h1
    simp only [hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    refine ⟨1, ?_⟩
    rw [PadicInt.coe_one, map_one, Subgroup.index, Nat.card_eq_fintype_card]
    exact h1
  · push_neg at htriv
    obtain ⟨t, ht, hne⟩ := htriv
    have hinv := plane_distribution_translation_invariant t ψ (ψ t • ψ) (fun x => by
      rw [LocallyConstant.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ V
      · rw [hψ.2.2 t ht x hx]
      · have htx : t * x ∉ V := fun h => hx (by simpa using V.mul_mem (V.inv_mem ht) h)
        rw [hψ.1 x hx, hψ.1 (t * x) htx, mul_zero])
    rw [map_smul, smul_eq_mul] at hinv
    have h0 : plQ ψ = 0 := by
      have : (ψ t - 1) * plQ ψ = 0 := by rw [sub_mul, hinv, one_mul, sub_self]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · exact h
    refine ⟨0, ?_⟩
    rw [h0, mul_zero, PadicInt.coe_zero, map_zero]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
