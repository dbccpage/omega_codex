import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Descent.ChainMap

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
open Finset

variable (p : ℕ) [Fact p.Prime] (t k : ℕ)

theorem koszulDifferential_add (f g : KoszulMultiComplex p t k) : KoszulDifferential₂ p t k (f + g) = KoszulDifferential₂ p t k f + KoszulDifferential₂ p t k g := by
  funext α
  simp only [KoszulDifferential₂, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> ring

theorem koszulDifferential_smul (c : KoszulGroupRing p t k) (f : KoszulMultiComplex p t k) : KoszulDifferential₂ p t k (c • f) = c • KoszulDifferential₂ p t k f := by
  funext α
  simp only [KoszulDifferential₂, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> ring

theorem koszulDifferential_sub (f g : KoszulMultiComplex p t k) : KoszulDifferential₂ p t k (f - g) = KoszulDifferential₂ p t k f - KoszulDifferential₂ p t k g := by
  funext α
  simp only [KoszulDifferential₂, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> ring

theorem koszulDifferential_sum {ι : Type} (s : Finset ι) (f : ι → KoszulMultiComplex p t k) :
    KoszulDifferential₂ p t k (∑ i ∈ s, f i) = ∑ i ∈ s, KoszulDifferential₂ p t k (f i) := by
  exact map_sum (AddMonoidHom.mk' (KoszulDifferential₂ p t k) (koszulDifferential_add p t k)) f s

theorem isInKoszulDegree_smul (n : ℕ) (c : KoszulGroupRing p t k) (f : KoszulMultiComplex p t k) (hf : IsInKoszulDegree p t k n f) :
    IsInKoszulDegree p t k n (c • f) := by
  intro α hα; simp [hf α hα]

theorem isInKoszulDegree_sub (n : ℕ) (f g : KoszulMultiComplex p t k) (hf : IsInKoszulDegree p t k n f) (hg : IsInKoszulDegree p t k n g) :
    IsInKoszulDegree p t k n (f - g) := by
  intro α hα; simp [hf α hα, hg α hα]

theorem isInKoszulDegree_sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → KoszulMultiComplex p t k)
    (hf : ∀ i ∈ s, IsInKoszulDegree p t k n (f i)) : IsInKoszulDegree p t k n (∑ i ∈ s, f i) := by
  intro α hα
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i hi => hf i hi α hα)

theorem isInKoszulDegree_koszulScalingMap (x u : Finset (Fin t) → KoszulGroupRing p t k) (n : ℕ)
    (hu : ∀ B : Finset (Fin t), B.card ≠ n → u B = 0) : IsInKoszulDegree p t k n (KoszulScalingMap p t k x u) := by
  intro α hα
  simp only [KoszulScalingMap]
  split_ifs with h
  · rw [hu _ (by rw [← sum_eq_card_koszulSupport t α h]; exact hα), mul_zero]
  · rfl

theorem koszulScalingMap_sum_mul (x : Finset (Fin t) → KoszulGroupRing p t k) (s : Finset (Fin t)) (c : Fin t → KoszulGroupRing p t k)
    (v : Fin t → Finset (Fin t) → KoszulGroupRing p t k) :
    KoszulScalingMap p t k x (fun B => ∑ i ∈ s, c i * v i B) = ∑ i ∈ s, c i • KoszulScalingMap p t k x (v i) := by
  funext α
  simp only [KoszulScalingMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : ∀ l, α l ≤ 1
  · simp_rw [if_pos h]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · simp_rw [if_neg h]
    simp

theorem ksg_insert (A : Finset (Fin t)) (i l : Fin t) (hi : i ∉ A) :
    koszulSign₂ t (insert i A) l = if i < l then -koszulSign₂ t A l else koszulSign₂ t A l := by
  unfold koszulSign₂
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hi])]; ring
  · rfl

theorem subsetSign_insert_self (A : Finset (Fin t)) (i : Fin t) (hi : i ∉ A) :
    koszulSign₂ t (insert i A) i = koszulSign₂ t A i := by
  rw [ksg_insert t A i i hi, if_neg (lt_irrefl i)]

theorem subsetSign_insert_insert_antisymm (A : Finset (Fin t)) (i l : Fin t) (hi : i ∉ A) (hl : l ∉ A) (hil : i ≠ l) :
    koszulSign₂ t (insert i A) i * koszulSign₂ t (insert l (insert i A)) l =
      -(koszulSign₂ t (insert l A) l * koszulSign₂ t (insert i (insert l A)) i) := by
  have hl' : l ∉ insert i A := by simp [hl, Ne.symm hil]
  have hi' : i ∉ insert l A := by simp [hi, hil]
  rw [subsetSign_insert_self t A i hi, subsetSign_insert_self t _ l hl', subsetSign_insert_self t A l hl,
    subsetSign_insert_self t _ i hi', ksg_insert t A i l hi, ksg_insert t A l i hl]
  rcases lt_or_gt_of_ne hil with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
  · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring

theorem koszulDescent_double_sum_eq_zero (A : Finset (Fin t)) (W : Finset (Fin t) → KoszulMultiComplex p t k) :
    ∑ i ∈ univ \ A, ((koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i) •
      ∑ l ∈ univ \ insert i A, ((koszulSign₂ t (insert l (insert i A)) l : KoszulGroupRing p t k) * KoszulGenerator p t k l) •
        W (insert l (insert i A)) = 0 := by
  set S := univ \ A with hSdef
  let g : Fin t × Fin t → KoszulMultiComplex p t k := fun x => if x.2 ≠ x.1 then
    (((koszulSign₂ t (insert x.1 A) x.1 : KoszulGroupRing p t k) * KoszulGenerator p t k x.1) *
      ((koszulSign₂ t (insert x.2 (insert x.1 A)) x.2 : KoszulGroupRing p t k) * KoszulGenerator p t k x.2)) •
        W (insert x.2 (insert x.1 A)) else 0
  have e1 : ∀ i ∈ S, ((koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i) •
      ∑ l ∈ univ \ insert i A, ((koszulSign₂ t (insert l (insert i A)) l : KoszulGroupRing p t k) * KoszulGenerator p t k l) •
        W (insert l (insert i A)) = ∑ l ∈ S, g (i, l) := by
    intro i _
    have hs : univ \ insert i A = S.filter (fun l => l ≠ i) := by
      ext l; simp [hSdef]; tauto
    rw [hs, Finset.sum_filter, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [g]
    split_ifs
    · rw [smul_smul]
    · rw [smul_zero]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product] at hx
    obtain ⟨i, l⟩ := x
    simp only [Prod.swap_prod_mk, g]
    by_cases hil : l = i
    · subst hil; simp
    · have hi : i ∉ A := by simpa [hSdef] using hx.1
      have hl : l ∉ A := by simpa [hSdef] using hx.2
      rw [if_pos hil, if_pos (Ne.symm hil),
        show W (insert l (insert i A)) = W (insert i (insert l A)) by rw [Finset.insert_comm],
        ← add_smul]
      have hs := congrArg (fun z : ℤ => (z : KoszulGroupRing p t k)) (subsetSign_insert_insert_antisymm t A i l hi hl (Ne.symm hil))
      push_cast at hs
      have hz : (koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i *
          ((koszulSign₂ t (insert l (insert i A)) l : KoszulGroupRing p t k) * KoszulGenerator p t k l) +
          (koszulSign₂ t (insert l A) l : KoszulGroupRing p t k) * KoszulGenerator p t k l *
          ((koszulSign₂ t (insert i (insert l A)) i : KoszulGroupRing p t k) * KoszulGenerator p t k i) = 0 := by
        linear_combination (KoszulGenerator p t k i * KoszulGenerator p t k l) * hs
      rw [hz, zero_smul]
  · intro x _ hx hsw
    apply hx
    obtain ⟨i, l⟩ := x
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
    simp only [g]
    rw [if_neg (by simp [hsw.1])]
  · intro x hx
    rw [Finset.mem_product] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  · intro x _
    exact Prod.swap_swap x

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
