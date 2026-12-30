import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Descent.LinearityAndSigns

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
open Finset

variable (p : ℕ) [Fact p.Prime] (t k : ℕ)

def koszulDescentCocycle (x : Finset (Fin t) → KoszulGroupRing p t k) (Φ : Finset (Fin t) → Finset (Fin t) → KoszulGroupRing p t k)
    (H : Finset (Fin t) → KoszulMultiComplex p t k) (A : Finset (Fin t)) : KoszulMultiComplex p t k :=
  KoszulScalingMap p t k x (Φ A) - ∑ i ∈ univ \ A,
    ((koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i) • H (insert i A)

theorem koszulDescentCocycle_congr (x : Finset (Fin t) → KoszulGroupRing p t k)
    (Φ : Finset (Fin t) → Finset (Fin t) → KoszulGroupRing p t k) (H H' : Finset (Fin t) → KoszulMultiComplex p t k)
    (A : Finset (Fin t)) (h : ∀ i, i ∉ A → H (insert i A) = H' (insert i A)) :
    koszulDescentCocycle p t k x Φ H A = koszulDescentCocycle p t k x Φ H' A := by
  unfold koszulDescentCocycle
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [h i (by simpa using hi)]

section
variable (σ : ℕ) (x : Finset (Fin t) → KoszulGroupRing p t k) (hx : IsKoszulSubsetFamily p t k σ x)
  (Φ : Finset (Fin t) → Finset (Fin t) → KoszulGroupRing p t k)
  (hΦ : ∀ A B, B.card ≠ A.card → Φ A B = 0)
  (hstep : ∀ A : Finset (Fin t), A.card < σ →
    KdK p t k (Φ A) = fun B => ∑ i ∈ Finset.univ \ A,
      (koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i * Φ (insert i A) B)
  (htop : ∀ A : Finset (Fin t), A.card = σ → KdK p t k (Φ A) = 0)
include hx hΦ hstep htop

theorem koszulDifferential_descentCocycle_eq_zero (H : Finset (Fin t) → KoszulMultiComplex p t k)
    (hz : ∀ A : Finset (Fin t), σ < A.card → H A = 0) (n : ℕ)
    (hH : ∀ A : Finset (Fin t), A.card = n + 1 → A.card ≤ σ →
      KoszulDifferential₂ p t k (H A) = koszulDescentCocycle p t k x Φ H A)
    (A : Finset (Fin t)) (hA : A.card = n) (hn : n ≤ σ) :
    KoszulDifferential₂ p t k (koszulDescentCocycle p t k x Φ H A) = 0 := by
  have hal : KoszulDifferential₂ p t k (KoszulScalingMap p t k x (Φ A)) = KoszulScalingMap p t k x (KdK p t k (Φ A)) :=
    koszulDifferential_koszulScalingMap p t k σ A.card x hx (Φ A) (fun B hB => hΦ A B hB) (by omega)
  have hcard : ∀ i ∈ univ \ A, (insert i A).card = n + 1 := by
    intro i hi
    rw [Finset.card_insert_of_notMem (by simpa using hi), hA]
  rcases Nat.lt_or_ge n σ with hlt | hge
  · have hK := koszulScalingMap_sum_mul p t k x (univ \ A)
      (fun i => (koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i) (fun i => Φ (insert i A))
    have e : ∑ i ∈ univ \ A, ((koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i) •
        KoszulDifferential₂ p t k (H (insert i A)) = ∑ i ∈ univ \ A,
        ((koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i) • koszulDescentCocycle p t k x Φ H (insert i A) :=
      Finset.sum_congr rfl (fun i hi => by
        rw [hH (insert i A) (hcard i hi) (by rw [hcard i hi]; omega)])
    unfold koszulDescentCocycle
    rw [koszulDifferential_sub, koszulDifferential_sum, hal, hstep A (by omega), hK]
    simp_rw [koszulDifferential_smul]
    rw [e]
    unfold koszulDescentCocycle
    simp only [smul_sub, Finset.sum_sub_distrib, sub_sub_cancel]
    exact koszulDescent_double_sum_eq_zero p t k A H
  · have hs : ∑ i ∈ univ \ A,
        ((koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i) • H (insert i A) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hz _ (by rw [hcard i hi]; omega), smul_zero])
    unfold koszulDescentCocycle
    rw [hs, sub_zero, hal, htop A (by omega)]
    funext α
    simp [KoszulScalingMap]

theorem exists_koszulDescent_primitives (hEx : KExact_Cut p) : ∀ d, d ≤ σ → ∃ H : Finset (Fin t) → KoszulMultiComplex p t k,
    (∀ A : Finset (Fin t), σ < A.card ∨ A.card + d ≤ σ → H A = 0) ∧
    (∀ A : Finset (Fin t), σ < A.card + d → A.card ≤ σ →
      IsInKoszulDegree p t k (A.card - 1) (H A) ∧ KoszulDifferential₂ p t k (H A) = koszulDescentCocycle p t k x Φ H A) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨0, fun _ _ => rfl, fun A h1 h2 => by omega⟩
  | succ d ih =>
    intro hd
    obtain ⟨H, hz, hH⟩ := ih (by omega)
    have hc : ∀ A : Finset (Fin t), ∃ h : KoszulMultiComplex p t k, A.card = σ - d →
        IsInKoszulDegree p t k (σ - d - 1) h ∧ KoszulDifferential₂ p t k h = koszulDescentCocycle p t k x Φ H A := by
      intro A
      by_cases hA : A.card = σ - d
      · have hcard : ∀ i ∈ univ \ A, (insert i A).card = σ - d + 1 := by
          intro i hi
          rw [Finset.card_insert_of_notMem (by simpa using hi), hA]
        have hdeg : IsInKoszulDegree p t k (σ - d - 1 + 1) (koszulDescentCocycle p t k x Φ H A) := by
          rw [show σ - d - 1 + 1 = σ - d by omega]
          refine isInKoszulDegree_sub p t k _ _ _ (isInKoszulDegree_koszulScalingMap p t k x (Φ A) _ (fun B hB => hΦ A B
            (by rw [hA]; exact hB))) (isInKoszulDegree_sum p t k _ _ _ (fun i hi => ?_))
          apply isInKoszulDegree_smul
          by_cases hle : (insert i A).card ≤ σ
          · have := (hH (insert i A) (by rw [hcard i hi]; omega) hle).1
            rwa [hcard i hi, Nat.add_sub_cancel] at this
          · rw [hz _ (Or.inl (by omega))]
            intro _ _; rfl
        have hcl := koszulDifferential_descentCocycle_eq_zero p t k σ x hx Φ hΦ hstep htop H (fun A h => hz A (Or.inl h))
          (σ - d) (fun A' h1 h2 => (hH A' (by omega) h2).2) A hA (by omega)
        obtain ⟨h, h1, h2⟩ := hEx t k (σ - d - 1) _ hdeg hcl
        exact ⟨h, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hA⟩
    choose hh hhp using hc
    let H' : Finset (Fin t) → KoszulMultiComplex p t k := fun A => if A.card = σ - d then hh A else H A
    have hGe : ∀ A : Finset (Fin t), σ - d ≤ A.card →
        koszulDescentCocycle p t k x Φ H' A = koszulDescentCocycle p t k x Φ H A := by
      intro A hA
      refine koszulDescentCocycle_congr p t k x Φ H' H A (fun i hi => ?_)
      have : (insert i A).card = A.card + 1 := Finset.card_insert_of_notMem hi
      simp only [H']
      rw [if_neg (by omega)]
    refine ⟨H', fun A hA => ?_, fun A h1 h2 => ?_⟩
    · simp only [H']
      rw [if_neg (by omega)]
      exact hz A (by omega)
    · by_cases hA : A.card = σ - d
      · simp only [H']
        rw [if_pos hA, hGe A (by omega), hA]
        exact hhp A hA
      · simp only [H']
        rw [if_neg hA, hGe A (by omega)]
        exact hH A (by omega) h2
end

theorem eval_e (f : KoszulMultiComplex p t k) (i : Fin t) :
    KoszulDifferential₂ p t k f (Pi.single i 1) = KoszulGenerator p t k i * f 0 := by
  simp only [KoszulDifferential₂]
  rw [Finset.sum_eq_single i]
  · have hs : koszulSign t (Pi.single i 1) i = 1 := by
      unfold koszulSign
      rw [Finset.sum_eq_zero (fun l hl => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        simp [hl.ne])]
      simp
    have hu : Function.update (Pi.single i 1 : Fin t → ℕ) i ((Pi.single i 1 : Fin t → ℕ) i - 1) = 0 := by
      funext l
      by_cases hl : l = i
      · subst hl; simp
      · simp [hl]
    rw [if_neg (by simp), hs, hu]
    simp [kc]
  · intro j _ hj
    rw [if_pos (by simp [hj])]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem aug_T (i : Fin t) : KoszulAugmentation p t k (KoszulGenerator p t k i) = 0 := by
  simp [KoszulGenerator, KoszulAugmentation]

theorem aug_N (i : Fin t) : KoszulAugmentation p t k (KoszulNormElement p t k i) = (p : 𝓞_ℂ_[p]) ^ k := by
  simp [KoszulNormElement, KoszulAugmentation, ZMod.card]

theorem koszul_descent_of_exact_of_kernel_of_degree : KExact_Cut p → KoszulKernelDegreeZero p → KoszulDifferentialRaisesDegree p → KoszulDescent p := by
  intro hEx hKer _ t k σ Φ _ hΦ hstep htop
  obtain ⟨x, hx⟩ := exists_isKoszulSubsetFamily p t k σ
  obtain ⟨H, hz, hH⟩ := exists_koszulDescent_primitives p t k σ x hx Φ hΦ hstep htop hEx σ le_rfl
  have hcl := koszulDifferential_descentCocycle_eq_zero p t k σ x hx Φ hΦ hstep htop H (fun A h => hz A (Or.inl h)) 0
    (fun A h1 h2 => (hH A (by omega) h2).2) ∅ rfl (Nat.zero_le _)
  have hT : ∀ i, KoszulGenerator p t k i * koszulDescentCocycle p t k x Φ H ∅ 0 = 0 := by
    intro i
    have := congrFun hcl (Pi.single i 1)
    rwa [eval_e] at this
  obtain ⟨c, hc⟩ := hKer t k _ hT
  have hk0 : KoszulScalingMap p t k x (Φ ∅) 0 = x ∅ * Φ ∅ ∅ := by
    simp [KoszulScalingMap, koszulSupport]
  have h1 : KoszulAugmentation p t k (koszulDescentCocycle p t k x Φ H ∅ 0) =
      (p : 𝓞_ℂ_[p]) ^ (k * σ) * KoszulAugmentation p t k (Φ ∅ ∅) := by
    simp only [koszulDescentCocycle, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      map_sum, map_mul, aug_T, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, hk0,
      hx.1, map_pow, map_natCast]
  have h2 : KoszulAugmentation p t k (koszulDescentCocycle p t k x Φ H ∅ 0) = c * (p : 𝓞_ℂ_[p]) ^ (k * t) := by
    rw [hc, map_smul, map_prod]
    simp_rw [aug_N]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, smul_eq_mul]
  exact ⟨c, by rw [← h1, h2, mul_comm]⟩

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
