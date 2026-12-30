import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.TriangularExample

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.Inst
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem inst_cell_eq {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (a : Lat p ι)
    (f : LocallyConstant (Lat p ι) ℂ_[p]) (hf : IsInd p f (cell p n a)) :
    f = residueCellIndicator₂ n (latticeResidues n a) := by
  ext x
  rw [χL_apply]
  by_cases hx : x ∈ cell p n a
  · rw [(hf x).1 hx, if_pos ((latticeReduction_eq_iff n x a).2 hx)]
  · rw [(hf x).2 hx, if_neg (fun h => hx ((latticeReduction_eq_iff n x a).1 h))]

theorem inst_H_char {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : LocallyConstant (Lat p ι) ℂ_[p]) (hm : ∀ x y, ψ (x + y) = ψ x * ψ y) :
    haarDistribution ψ = 1 ∨ haarDistribution ψ = 0 := by
  by_cases h : ∀ x, ψ x = 1
  · have : ψ = 1 := LocallyConstant.ext h
    left; rw [this, haarDistribution_one]
  · push_neg at h
    obtain ⟨t, ht⟩ := h
    have hinv := haarDistribution_invariant _ (preservesCongruences_add_const t) ψ (ψ t • ψ) (fun x => by
      rw [LocallyConstant.smul_apply, smul_eq_mul, hm, mul_comm])
    rw [map_smul, smul_eq_mul] at hinv
    have : (ψ t - 1) * haarDistribution ψ = 0 := by rw [sub_mul, hinv, one_mul, sub_self]
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (sub_eq_zero.1 h') ht
    · right; exact h'

theorem inst_W : HaarMeasureInstance p := by
  intro h m
  refine ⟨haarDistribution, fun ψ h0 hm => H_char ψ h0 hm, fun a f hf => ?_, fun a f hf => ?_⟩
  · have := norm_haarDistribution_le f m (cell_lev f m a hf) (forall_norm_indicator_le_one f _ hf)
    rw [Real.rpow_natCast]
    simpa [Fintype.card_fin, mul_comm] using this
  · rw [inst_cell_eq 1 a f hf, H_χL, norm_inv, norm_pow, padicComplex_norm_prime₃, inv_pow, inv_inv,
      Fintype.card_fin, one_mul]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.Inst
