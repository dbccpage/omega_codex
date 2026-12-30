import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Statements

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
open Finset

variable (p : ℕ) [Fact p.Prime] (t k : ℕ)

theorem KT_mul_KN (i : Fin t) : KoszulGenerator p t k i * KoszulNormElement p t k i = 0 := by
  unfold KoszulGenerator KoszulNormElement
  rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_zero]
  refine Fintype.sum_equiv (Equiv.addLeft 1) _ _ (fun j => ?_)
  simp only [AddMonoidAlgebra.single_mul_single, one_mul, Equiv.coe_addLeft, Pi.single_add]

theorem koszulNorm_mul_self (i : Fin t) :
    KoszulNormElement p t k i * KoszulNormElement p t k i = ((p : KoszulGroupRing p t k) ^ k) * KoszulNormElement p t k i := by
  have h : ∀ j : ZMod (p ^ k),
      AddMonoidAlgebra.single (Pi.single i j) (1 : 𝓞_ℂ_[p]) * KoszulNormElement p t k i = KoszulNormElement p t k i := by
    intro j
    unfold KoszulNormElement
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun l => ?_)
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, Equiv.coe_addLeft, Pi.single_add]
  calc KoszulNormElement p t k i * KoszulNormElement p t k i
      = ∑ j : ZMod (p ^ k), AddMonoidAlgebra.single (Pi.single i j) (1 : 𝓞_ℂ_[p]) *
          KoszulNormElement p t k i := by
        nth_rewrite 1 [KoszulNormElement]; rw [Finset.sum_mul]
    _ = ∑ _j : ZMod (p ^ k), KoszulNormElement p t k i := Finset.sum_congr rfl (fun j _ => h j)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast; ring

def normProductElement (σ : ℕ) (A : Finset (Fin t)) : KoszulGroupRing p t k :=
  ∑ B ∈ A.powerset, if B.card ≤ σ then
    (-1 : KoszulGroupRing p t k) ^ B.card * ((p : KoszulGroupRing p t k) ^ k) ^ (σ - B.card) * ∏ i ∈ B, KoszulNormElement p t k i
  else 0

theorem x_empty (σ : ℕ) : normProductElement p t k σ ∅ = (p : KoszulGroupRing p t k) ^ (k * σ) := by
  simp [normProductElement, pow_mul]

theorem koszulGenerator_mul_normProductElement_insert (σ : ℕ) (A : Finset (Fin t)) (i : Fin t) (hi : i ∉ A) :
    KoszulGenerator p t k i * normProductElement p t k σ (insert i A) = KoszulGenerator p t k i * normProductElement p t k σ A := by
  unfold normProductElement
  rw [Finset.sum_powerset_insert hi, mul_add, add_eq_left, Finset.mul_sum]
  refine Finset.sum_eq_zero (fun B hB => ?_)
  have hiB : i ∉ B := fun h => hi (Finset.mem_powerset.mp hB h)
  split_ifs
  · rw [Finset.prod_insert hiB]
    linear_combination ((-1 : KoszulGroupRing p t k) ^ (insert i B).card *
      ((p : KoszulGroupRing p t k) ^ k) ^ (σ - (insert i B).card) * ∏ l ∈ B, KoszulNormElement p t k l) * KT_mul_KN p t k i
  · rw [mul_zero]

theorem koszulNorm_mul_normProductElement_eq_zero (σ : ℕ) (A : Finset (Fin t)) (i : Fin t) (hA : A.card ≤ σ) (hi : i ∈ A) :
    KoszulNormElement p t k i * normProductElement p t k σ A = 0 := by
  have hA' : A = insert i (A.erase i) := (Finset.insert_erase hi).symm
  have hc : (A.erase i).card + 1 = A.card := Finset.card_erase_add_one hi
  rw [hA']
  unfold normProductElement
  rw [Finset.sum_powerset_insert (Finset.notMem_erase i A), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_eq_zero (fun B hB => ?_)
  have hBs : B ⊆ A.erase i := Finset.mem_powerset.mp hB
  have hiB : i ∉ B := fun h => Finset.notMem_erase i A (hBs h)
  have hb := Finset.card_le_card hBs
  have hcard : (insert i B).card = B.card + 1 := Finset.card_insert_of_notMem hiB
  obtain ⟨m, hm⟩ : ∃ m, σ - B.card = m + 1 := ⟨σ - B.card - 1, by omega⟩
  have hm' : σ - (B.card + 1) = m := by omega
  rw [if_pos (by omega), if_pos (by omega), Finset.prod_insert hiB, hcard, hm',
    show σ - B.card = m + 1 from hm]
  linear_combination (-((-1 : KoszulGroupRing p t k) ^ B.card * ((p : KoszulGroupRing p t k) ^ k) ^ m *
    ∏ l ∈ B, KoszulNormElement p t k l)) * koszulNorm_mul_self p t k i

theorem exists_isKoszulSubsetFamily (σ : ℕ) : ∃ x, IsKoszulSubsetFamily p t k σ x :=
  ⟨normProductElement p t k σ, x_empty p t k σ, fun A i _ hi => koszulGenerator_mul_normProductElement_insert p t k σ A i hi,
    fun A i hA hi => koszulNorm_mul_normProductElement_eq_zero p t k σ A i hA hi⟩

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
