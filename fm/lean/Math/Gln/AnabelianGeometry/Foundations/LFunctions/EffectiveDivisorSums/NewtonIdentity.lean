import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.Shift

noncomputable section

namespace PadicSections
namespace G

open EffectiveDivisorDegree EffectiveDivisorWeight

private lemma sum_Icc_ite_dvd_eq_sum_mul {R : Type} [CommRing R] (k n : ℕ) (hk : 0 < k) (G : ℕ → R) :
    ∑ m ∈ Finset.Icc 1 n, (if k ∣ m then G m else 0)
      = ∑ j ∈ Finset.Icc 1 n, (if j * k ≤ n then G (j * k) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun j => j * k) (fun m => m / k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨Nat.mul_pos hj.1.1 hk, hj.2⟩, dvd_mul_left k j⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd h1 h3) hk, le_trans (Nat.div_le_self m k) h2⟩, ?_⟩
    rw [Nat.div_mul_cancel h3]; exact h2
  · intro j _
    exact Nat.mul_div_cancel j hk
  · intro m hm
    simp only [Finset.mem_filter] at hm
    exact Nat.div_mul_cancel hm.2
  · intro j _
    rfl

namespace EffectiveDivisorNewtonIdentity

theorem newton_holds : EulerProductNewtonIdentity := by
  intro R _ X d c hd hfin
  classical
  have hA : ∀ n, effSum d c n = ∑ D ∈ S d hd hfin n, cp c D := fun n =>
    finsum_mem_eq_finite_toFinset_sum (fun D : X →₀ ℕ => D.prod fun x e => c x ^ e)
      (finite_setOf_finsupp_deg_eq d hd hfin n)
  have hdeg0 : ∀ n (D : X →₀ ℕ), D ∈ S d hd hfin n → ∀ x, D x * d x ≤ n := by
    intro n D hD x
    have := le_deg d D x
    rw [(mem_S d hd hfin n D).mp hD] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [hA, Finset.sum_eq_single (0 : X →₀ ℕ)]
    · exact Finsupp.prod_zero_index
    · intro D hD hne
      exfalso; apply hne
      ext x
      rw [Finsupp.zero_apply]
      have h1 := hdeg0 0 D hD x
      have h2 := hd x
      rcases mul_eq_zero.mp (Nat.le_zero.mp h1) with h | h
      · exact h
      · omega
    · intro h0; exfalso; apply h0
      rw [mem_S]; unfold deg; exact Finsupp.sum_zero_index
  · intro n hn
    set Y := (finite_le d hfin n).toFinset with hYdef
    have memY : ∀ x, x ∈ Y ↔ d x ≤ n := fun x => by rw [hYdef, Set.Finite.mem_toFinset]; rfl
    have hsupp : ∀ D ∈ S d hd hfin n, D.support ⊆ Y := by
      intro D hD x hx
      rw [memY]
      have hx' : D x ≠ 0 := Finsupp.mem_support_iff.mp hx
      exact le_trans (Nat.le_mul_of_pos_left (d x) (Nat.pos_of_ne_zero hx')) (hdeg0 n D hD x)
    have hnD : ∀ D ∈ S d hd hfin n,
        (n : R) = ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n, (if j ≤ D x then (d x : R) else 0) := by
      intro D hD
      have e1 : n = ∑ x ∈ Y, D x * d x := by
        have := (mem_S d hd hfin n D).mp hD
        unfold deg at this
        rw [Finsupp.sum_of_support_subset D (hsupp D hD) (fun x e => e * d x)
          (fun _ _ => zero_mul _)] at this
        exact this.symm
      have e2 : (n : R) = ((∑ x ∈ Y, D x * d x : ℕ) : R) := congrArg _ e1
      rw [e2, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      have hDx : D x ≤ n := le_trans (Nat.le_mul_of_pos_right (D x) (hd x)) (hdeg0 n D hD x)
      have : (Finset.Icc 1 n).filter (fun j => j ≤ D x) = Finset.Icc 1 (D x) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [this, Nat.card_Icc, Nat.add_sub_cancel]
    have hL : (n : R) * ∑ D ∈ S d hd hfin n, cp c D
        = ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n, (if j * d x ≤ n then
            (d x : R) * (c x ^ j * ∑ D ∈ S d hd hfin (n - j * d x), cp c D) else 0) := by
      calc (n : R) * ∑ D ∈ S d hd hfin n, cp c D
          = ∑ D ∈ S d hd hfin n, ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n,
              (if j ≤ D x then (d x : R) * cp c D else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D hD => ?_
            rw [hnD D hD, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [ite_mul, zero_mul]
        _ = ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n, ∑ D ∈ S d hd hfin n,
              (if j ≤ D x then (d x : R) * cp c D else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            split_ifs with hj
            · rw [shift d c hd hfin n x j hj]
            · rw [Finset.sum_eq_zero, mul_zero]
              intro D hD
              exfalso; apply hj
              rw [Finset.mem_filter] at hD
              exact le_trans (Nat.mul_le_mul_right _ hD.2) (hdeg0 n D hD.1 x)
    have hP : ∀ m, 1 ≤ m → m ≤ n →
        powSum d c m = ∑ x ∈ Y.filter (fun x => d x ∣ m), (d x : R) * c x ^ (m / d x) := by
      intro m hm hmn
      unfold powSum
      have hset : {x : X | d x ∣ m} = ↑(Y.filter (fun x => d x ∣ m)) := by
        ext x
        rw [Finset.mem_coe, Finset.mem_filter, memY]
        exact ⟨fun h => ⟨le_trans (Nat.le_of_dvd hm h) hmn, h⟩, fun h => h.2⟩
      rw [hset, finsum_mem_coe_finset]
    have hR : ∑ m ∈ Finset.Icc 1 n, powSum d c m * ∑ D ∈ S d hd hfin (n - m), cp c D
        = ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n, (if j * d x ≤ n then
            (d x : R) * (c x ^ j * ∑ D ∈ S d hd hfin (n - j * d x), cp c D) else 0) := by
      calc _ = ∑ m ∈ Finset.Icc 1 n, ∑ x ∈ Y, (if d x ∣ m then
              (d x : R) * (c x ^ (m / d x) * ∑ D ∈ S d hd hfin (n - m), cp c D) else 0) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_Icc] at hm
            rw [hP m hm.1 hm.2, Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
        _ = ∑ x ∈ Y, ∑ m ∈ Finset.Icc 1 n, (if d x ∣ m then
              (d x : R) * (c x ^ (m / d x) * ∑ D ∈ S d hd hfin (n - m), cp c D) else 0) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            refine (sum_Icc_ite_dvd_eq_sum_mul (d x) n (hd x) (fun m => (d x : R) *
              (c x ^ (m / d x) * ∑ D ∈ S d hd hfin (n - m), cp c D))).trans ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Nat.mul_div_cancel j (hd x)]
    simp only [hA]
    rw [hL, hR]

end EffectiveDivisorNewtonIdentity
end G
end PadicSections
