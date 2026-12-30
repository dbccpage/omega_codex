import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RamifiedFibreCount

open Classical in
theorem count_fib {β : Type*} {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (f : Fin (m * d) → β) (P : β → Prop)
    (hf : ∀ c, P (f c)) (hcls : ∀ c, (Finset.univ.filter fun c' => f c' = f c).card = m)
    (exists_place_above₆ : Nat.card {y // P y} = d) (y : β) (hy : P y) :
    (Finset.univ.filter fun c => y = f c).card = m := by
  classical
  have hfin : Finite {y // P y} := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite {y // P y}
  let g : Fin (m * d) → {y // P y} := fun c => ⟨f c, hf c⟩
  have hcard : (Finset.univ.image g).card * m = m * d := by
    have h := Finset.card_eq_sum_card_image g Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hsum : ∑ x ∈ Finset.univ.image g, (Finset.univ.filter fun c => g c = x).card =
        ∑ _x ∈ Finset.univ.image g, m := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
      refine Eq.trans ?_ (hcls c)
      congr 1
      ext c'
      simp [g, Subtype.ext_iff]
    refine Eq.symm (h.trans (hsum.trans ?_))
    rw [Finset.sum_const, smul_eq_mul]
  have himg : Finset.univ.image g = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_eq_nat_card, exists_place_above₆]
    exact Nat.eq_of_mul_eq_mul_right hm (hcard.trans (mul_comm m d))
  have hmem : (⟨y, hy⟩ : {y // P y}) ∈ Finset.univ.image g := by
    rw [himg]; exact Finset.mem_univ _
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hmem
  have hyc : y = f c := (congrArg Subtype.val hc).symm
  refine Eq.trans ?_ (hcls c)
  congr 1
  ext c'
  simp [hyc, eq_comm]

end ArtinAllFieldsProofs.RamifiedFibreCount
