import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

def FrobeniusTwistSynonym (L : Type) : Type := L

instance instFieldFrobeniusTwistSynonym {L : Type} [Field L] : Field (FrobeniusTwistSynonym L) := inferInstanceAs (Field L)

def isFrobeniusIndependent {L : Type} [Field L] (p e : ℕ) {m : ℕ} (u : Fin m → L) : Prop :=
  ∀ w : Fin m → L, ∑ j, w j ^ p ^ e * u j = 0 → w = 0

theorem neg_pow_expChar_pow_eq_neg {L : Type} [Field L] (p e : ℕ) [ExpChar L p] (a : L) :
    (-a) ^ p ^ e = -(a ^ p ^ e) := by
  have := map_neg (iterateFrobenius L p e) a
  simpa only [iterateFrobenius_def] using this

theorem exists_eq_sum_of_maximal_isFrobeniusIndependent {K L : Type} [Field K] [Field L] [Algebra K L] (p e : ℕ) [ExpChar L p]
    (S : IntermediateField K L) {m : ℕ} (u : Fin m → L) (hFI : isFrobeniusIndependent p e u)
    (hmax : ∀ x ∈ S, ¬ isFrobeniusIndependent p e (Fin.cons x u : Fin (m + 1) → L)) :
    ∀ x ∈ S, ∃ w : Fin m → L, x = ∑ j, w j ^ p ^ e * u j := by
  intro x hx
  have h := hmax x hx
  simp only [isFrobeniusIndependent, not_forall] at h
  obtain ⟨w, hw, hne⟩ := h
  rw [Fin.sum_univ_succ] at hw
  simp only [Fin.cons_zero, Fin.cons_succ] at hw
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (expChar_ne_zero L p)
  have h0 : w 0 ≠ 0 := by
    intro h0
    apply hne
    rw [h0, zero_pow hq, zero_mul, zero_add] at hw
    have := hFI (fun j => w j.succ) hw
    funext i
    refine Fin.cases h0 (fun j => congrFun this j) i
  refine ⟨fun j => -(w j.succ) / w 0, ?_⟩
  have hs : ∑ j, (-(w j.succ) / w 0) ^ p ^ e * u j =
      -(∑ j, w j.succ ^ p ^ e * u j) / w 0 ^ p ^ e := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, neg_pow_expChar_pow_eq_neg]
    ring
  rw [hs, eq_div_iff (pow_ne_zero _ h0)]
  linear_combination hw

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
