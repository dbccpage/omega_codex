import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem finiteLayerUniqueGoodReduction_of_hurwitz (hN0 : UnramifiedLayerFinite) (hurwitzStatement : UnramifiedLayerHurwitz) (hAbv : GoodRingsAboveInUnramifiedLayer)
    (hBel : GoodRingBelowUnramifiedLayer) (hR4 : GoodReductionGeneraSumEq) : FiniteLayerUniqueGoodReduction := by
  classical
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN gN hg1 hgen
  obtain ⟨hle, hfin0⟩ := hN0 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN
  have hgen0 := hurwitzStatement hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgen
  obtain ⟨⟨m, w, gs, hinj, hgood, hall, hsum⟩, -, -⟩ := hR4 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgen
  obtain ⟨⟨m0, u, hs, hinj0, hgood0, hall0, hsum0⟩, -, -⟩ := hR4 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn _ hfin0 _ hgen0
  have hl0 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl.pos
  have hgi : ∀ i, 1 ≤ gs i ∧ gs i ≤ gN := fun i => ⟨(hgood i).1, by
    have := Finset.single_le_sum (f := gs) (fun j _ => le_trans zero_le_one (hgood j).1)
      (Finset.mem_univ i)
    omega⟩
  have hov : ∀ j, ∃ i, (u j).comap (IntermediateField.inclusion hle).toRingHom = w i ∧
      hs j = (l : ℤ) ^ (2 * (gs i).toNat) * (gs i - 1) + 1 := by
    intro j
    obtain ⟨gv, hv⟩ := hBel hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN hle (u j) (hs j) (hgood0 j).2
    have hug := (hAbv hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN hle gN hgen _ gv hv).2 (u j) rfl
    have he := grdOne2R5_good_unique (hgood0 j).2 hug
    have hgv : 1 ≤ gv := by
      have h1 := (hgood0 j).1
      have hpos : (0 : ℤ) < (l : ℤ) ^ (2 * gv.toNat) := pow_pos hl0 _
      by_contra hc
      push Not at hc
      have : (l : ℤ) ^ (2 * gv.toNat) * (gv - 1) < 0 := mul_neg_of_pos_of_neg hpos (by omega)
      omega
    obtain ⟨i, hi⟩ := hall _ gv hgv hv
    refine ⟨i, hi.symm, ?_⟩
    have hw : grdOneGood (grdOneIota (k₁ := k₁) N) O
        ((u j).comap (IntermediateField.inclusion hle).toRingHom) (gs i) := by
      rw [← hi]; exact (hgood i).2
    have : gv = gs i := grdOne2R5_good_unique hv hw
    rw [he, this]
  choose ix hix using hov
  have exists_place_above₆ : ∀ i, (Finset.univ.filter (fun j => ix j = i)).card = l ^ (2 * (gN - gs i)).toNat := by
    intro i
    have hc := (hAbv hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN hle gN hgen (w i) (gs i) (hgood i).2).1
    rw [← hc, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    let f : {j // ix j = i} → {u' : ValuationSubring (IntermediateField.fixedField (grdOneH0 (l := l) N)) //
        u'.comap (IntermediateField.inclusion hle).toRingHom = w i} :=
      fun j => ⟨u j.1, by rw [(hix j.1).1, j.2]⟩
    refine Nat.card_congr (Equiv.ofBijective f ⟨fun a b hab => ?_, fun b => ?_⟩)
    · exact Subtype.ext (hinj0 (congrArg Subtype.val hab))
    · obtain ⟨u', hu'⟩ := b
      have hg' := (hAbv hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN hle gN hgen (w i) (gs i) (hgood i).2).2 u' hu'
      have hge : 1 ≤ (l : ℤ) ^ (2 * (gs i).toNat) * (gs i - 1) + 1 := by
        have := (hgi i).1
        have : 0 ≤ (l : ℤ) ^ (2 * (gs i).toNat) * (gs i - 1) :=
          mul_nonneg (pow_pos hl0 _).le (by omega)
        omega
      obtain ⟨j, hj⟩ := hall0 u' _ hge hg'
      refine ⟨⟨j, hinj (((hix j).1.symm.trans (by rw [hj])).trans hu')⟩, Subtype.ext hj⟩
  have hsumZ : ∑ j, hs j = ∑ i, ((l ^ (2 * (gN - gs i)).toNat : ℕ) : ℤ) *
      ((l : ℤ) ^ (2 * (gs i).toNat) * (gs i - 1) + 1) := by
    rw [← Finset.sum_fiberwise Finset.univ ix hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (fun j hj => (hix j).2.trans (by rw [(Finset.mem_filter.1 hj).2])),
      Finset.sum_const, exists_place_above₆ i, nsmul_eq_mul]
  have hcP : ∀ i, ((l ^ (2 * (gN - gs i)).toNat : ℕ) : ℤ) * (l : ℤ) ^ (2 * (gs i).toNat) =
      (l : ℤ) ^ (2 * gN.toNat) := by
    intro i
    push_cast
    rw [← pow_add]
    congr 1
    have := hgi i
    omega
  have key : ∑ i, ((l ^ (2 * (gN - gs i)).toNat : ℕ) : ℤ) = (l : ℤ) ^ (2 * gN.toNat) * (m - 1) + 1 := by
    have h2 : ∑ i, ((l ^ (2 * (gN - gs i)).toNat : ℕ) : ℤ) *
        ((l : ℤ) ^ (2 * (gs i).toNat) * (gs i - 1) + 1) =
        ∑ i, ((l : ℤ) ^ (2 * gN.toNat) * gs i - (l : ℤ) ^ (2 * gN.toNat) +
          ((l ^ (2 * (gN - gs i)).toNat : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [mul_add, ← mul_assoc, hcP i, mul_one]; ring
    rw [← hsumZ, hsum0, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linear_combination -h2
  have hex : ∃ i, gs i = gN := by
    by_contra hno
    push Not at hno
    have hdvd : (l : ℤ) ∣ ∑ i, ((l ^ (2 * (gN - gs i)).toNat : ℕ) : ℤ) :=
      Finset.dvd_sum fun i _ => by
        have h1 : (2 * (gN - gs i)).toNat ≠ 0 := by
          have := hgi i; have := hno i; omega
        exact_mod_cast dvd_pow_self l h1
    have hPd : (l : ℤ) ∣ (l : ℤ) ^ (2 * gN.toNat) := dvd_pow_self _ (by omega)
    rw [key] at hdvd
    have h1 : (l : ℤ) ∣ 1 := by
      have := dvd_sub hdvd (dvd_mul_of_dvd_left hPd ((m : ℤ) - 1))
      simpa using this
    have := Int.eq_one_of_dvd_one hl0.le h1
    have := hl.one_lt
    omega
  obtain ⟨i0, hi0⟩ := hex
  refine ⟨w i0, hi0 ▸ (hgood i0).2, fun v hv => ?_⟩
  obtain ⟨i', hi'⟩ := hall v gN hg1 hv
  have hw' : grdOneGood (grdOneIota (k₁ := k₁) N) O v (gs i') := by rw [← hi']; exact (hgood i').2
  have hgi' : gs i' = gN := grdOne2R5_good_unique hw' hv
  rw [← hi']
  by_contra hne
  have hne' : i' ≠ i0 := fun h => hne (by rw [h])
  have : gs i' + gs i0 ≤ ∑ i, gs i := by
    rw [← Finset.sum_pair hne']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => le_trans zero_le_one (hgi j).1)
  omega

end G
end PadicSections
