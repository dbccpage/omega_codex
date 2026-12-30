import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.FrobeniusOnPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace WittQuotientFinite

open FrobeniusLevelData

variable {X : FrobeniusLevelData}

theorem expand (hX : X.IsFrobeniusLevelData) (n : ℕ) (w : X.Wk) :
    ∃ (c : Fin n → X.k) (w' : X.Wk), w = ∑ i : Fin n,
      Function.surjInv IsLocalRing.residue_surjective (c i) * X.pk ^ (i : ℕ) + X.pk ^ n * w' := by
  set t := Function.surjInv (IsLocalRing.residue_surjective (R := X.Wk))
  induction n generalizing w with
  | zero => exact ⟨Fin.elim0, w, by simp⟩
  | succ n ih =>
    obtain ⟨c, w', hw⟩ := ih w
    have hm : w' - t (IsLocalRing.residue X.Wk w') ∈ IsLocalRing.maximalIdeal X.Wk := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub,
        Function.surjInv_eq (IsLocalRing.residue_surjective (R := X.Wk)), sub_self]
    rw [PAdicIdealPowers.maxI hX, Ideal.mem_span_singleton'] at hm
    obtain ⟨w'', hw''⟩ := hm
    refine ⟨Fin.snoc c (IsLocalRing.residue X.Wk w'), w'', ?_⟩
    rw [Fin.sum_univ_castSucc, hw]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [add_assoc]
    congr 1
    have : w' = t (IsLocalRing.residue X.Wk w') + w'' * X.pk := by rw [hw'']; ring
    conv_lhs => rw [this]
    ring

theorem W_finite (hX : X.IsFrobeniusLevelData) : Finite X.Wk := by
  have := PAdicIdealPowers.finite_residue_field hX
  refine Finite.of_surjective (fun c : Fin X.κ → X.k => ∑ i : Fin X.κ,
      Function.surjInv IsLocalRing.residue_surjective (c i) * X.pk ^ (i : ℕ)) (fun w => ?_)
  obtain ⟨c, w', hw⟩ := expand hX X.κ w
  refine ⟨c, ?_⟩
  rw [hw, PAdicIdealPowers.pk_pow_kappa_eq_zero hX, zero_mul, add_zero]

end WittQuotientFinite
end Hzk
end G
end PadicSections
