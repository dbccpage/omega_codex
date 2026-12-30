import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdeleClassTwists
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.MultisetCounts

open Complex
open scoped Classical

namespace GeneralLinearForms.Proofs₂.GammaFactorIwahoriFixedVectors
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.IwahoriExponentProducts

variable {A : Type}

theorem list_count_eq_of_lawfulBEq {α : Type} (b1 b2 : BEq α) [h1 : @LawfulBEq α b1] [h2 : @LawfulBEq α b2] (a : α) (l : List α) :
    @List.count α b1 a l = @List.count α b2 a l := by
  have : b1 = b2 := by
    obtain ⟨f⟩ := b1
    obtain ⟨g⟩ := b2
    congr
    funext x y
    rw [Bool.eq_iff_iff]
    exact (@beq_iff_eq α ⟨f⟩ h1 x y).trans (@beq_iff_eq α ⟨g⟩ h2 x y).symm
  subst this
  rfl

theorem cnt (M : Multiset (A × ℂ)) (η : A) (z : ℂ) :
    ((M.filter fun y => y.1 = η).map Prod.snd).count z = M.count (η, z) := by
  rw [Multiset.count_map, Multiset.filter_filter, Multiset.count_eq_card_filter_eq]
  congr 1
  refine Multiset.filter_congr fun y _ => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h2.symm h1
  · intro h; rw [← h]; exact ⟨rfl, rfl⟩

theorem sh {c c' : ℂ} (hc : c' * c = 1) (L : Multiset (A × ℂ)) (η : A) (z : ℂ) :
    (L.map fun y => (y.1, y.2 * c)).count (η, z) = L.count (η, z * c') := by
  have c0 : c ≠ 0 := right_ne_zero_of_mul_eq_one hc
  have inj : Function.Injective fun y : A × ℂ => (y.1, y.2 * c) := fun a b h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (mul_right_cancel₀ c0 h2)
  have := Multiset.count_map_eq_count' _ L inj (η, z * c')
  simpa [mul_assoc, hc] using this

theorem main : IwahoriForms.St_fix → ShiftedMultiplicityDifferences := by
  intro _ A _ Q r γ x p n N hQ hγ hp hN hl hs hE
  have Q0 : 0 < Q := by linarith
  have hcc : ∀ i, ((Q ^ x i : ℝ) : ℂ) * ((Q ^ (-x i) : ℝ) : ℂ) = 1 := fun i => by
    rw [← ofReal_mul, ← Real.rpow_add Q0, add_neg_cancel, Real.rpow_zero, ofReal_one]
  have c0 : ∀ i, ((Q ^ (-x i) : ℝ) : ℂ) ≠ 0 := fun i => right_ne_zero_of_mul_eq_one (hcc i)
  obtain ⟨Γ, hΓd⟩ : ∃ Γ, Γ = ∑ i, ((γ i : Multiset (A × ℂ)).map fun y => (y.1, y.2 * ((Q ^ (-x i) : ℝ) : ℂ))) := ⟨_, rfl⟩
  have hΓ : ∀ η z, Γ.count (η, z) = ∑ i, (γ i).count (η, z * (Q ^ x i : ℝ)) := fun η z => by
    rw [hΓd, Multiset.count_sum']
    exact Finset.sum_congr rfl fun i _ => by
      rw [sh (hcc i), Multiset.coe_count]
      exact list_count_eq_of_lawfulBEq _ _ _ _
  have hP : ∀ η z, (∑ i, (p i η).map (· * ((Q ^ (-x i) : ℝ) : ℂ))).count z = ∑ i, (p i η).count (z * (Q ^ x i : ℝ)) := fun η z => by
    rw [Multiset.count_sum']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [count_mul _ (c0 i), div_eq_iff (c0 i) |>.2 (by rw [mul_assoc, hcc, mul_one])]
  have key : ∀ η, (Γ.filter fun y => y.1 = η).map Prod.snd = (N.filter fun y => y.1 = η).map Prod.snd := fun η => by
    refine (core (Q : ℂ) (by simpa [abs_of_pos Q0] using hQ) _ _ (∑ i, (p i η).map (· * ((Q ^ (-x i) : ℝ) : ℂ))) ?_ ?_ ?_ fun z hz => ?_).2
    · rw [← Multiset.count_eq_zero, cnt, Multiset.count_eq_zero]
      exact fun h => hN _ h rfl
    · rw [← Multiset.count_eq_zero, cnt, hΓ]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [zero_mul]
      exact List.count_eq_zero.2 fun h => hγ i _ h rfl
    · rw [← Multiset.count_eq_zero, hP]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [zero_mul]
      exact Multiset.count_eq_zero.2 (hp i η)
    · rw [cnt, cnt, cnt, cnt, hΓ, hΓ, hP, ← hE η z hz]
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_mul_eq_mul_div]
  have fin : Γ = N := by
    ext ⟨η, z⟩
    rw [← cnt, ← cnt N, key]
  refine ⟨?_, hΓd ▸ fin⟩
  have hcard : ∑ i, (γ i).length = ∑ i, n i := by
    rw [hs, ← fin, hΓd, Multiset.card_sum]
    simp
  exact fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => hl i).1 hcard i (Finset.mem_univ i)

end GeneralLinearForms.Proofs₂.GammaFactorIwahoriFixedVectors
