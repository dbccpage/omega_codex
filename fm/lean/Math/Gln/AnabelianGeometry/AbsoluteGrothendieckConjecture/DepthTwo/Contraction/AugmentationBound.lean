import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Contraction.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.FourierAnalysis

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.K

noncomputable section

open AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

variable {p : ℕ} [Fact p.Prime]

theorem complexPadic_norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  rw [Padic.norm_p] at h
  simpa using h

theorem exists_isPrimitiveRoot_prime_pow_complexPadic (k : ℕ) : ∃ ω : ℂ_[p], IsPrimitiveRoot ω (p ^ k) := by
  have hqpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : NeZero ((p ^ k : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 hqpos.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (p ^ k) ℂ_[p])
    (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hqpos).ne')
  exact ⟨z, Polynomial.isRoot_cyclotomic_iff.1 hz⟩

theorem groupRingEvalAtRoots_pt {h k : ℕ} {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω (p ^ k))
    (y : (Fin h → ZMod (p ^ k)) → ℂ_[p]) (t : Fin h → ZMod (p ^ k)) :
    groupRingEvalAtRoots p y (fun m => ω ^ (t m).val) = ∑ a, y a * ∏ m, rootOfUnityChar ω (t m * a m) := by
  unfold groupRingEvalAtRoots
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← rootOfUnityChar_pow_val hω]
  rfl

theorem norm_sum_coeff_le_of_contraction_eq_zero {h k j : ℕ} (y : Finset (Fin h) → (Fin h → ZMod (p ^ k)) → ℂ_[p]) (B : ℝ)
    (s : Fin h → ℂ_[p]) (q : Fin h → Fin h → ZMod (p ^ k)) (π : Equiv.Perm (Fin h))
    (ε : Finset (Fin h) → Fin h → ℂ_[p])
    (hs : ∀ i, s i ≠ 0) (hε : ∀ J' i, i ∉ J' → ε J' i ≠ 0) (hy : ∀ J a, ‖y J a‖ ≤ B)
    (hrel : ∀ J' : Finset (Fin h), J'.card + 1 = j → ∀ ζ : Fin h → ℂ_[p],
      (∀ m, ζ m ^ (p ^ k) = 1) →
      ∑ i ∈ Finset.univ \ J', ε J' i * contractionCoeffAtRoots p s q π i ζ * groupRingEvalAtRoots p (y (insert i J')) ζ = 0)
    (J : Finset (Fin h)) (hJ : J.card = j) :
    ‖∑ a, y J a‖ ≤ B * ((p : ℝ)⁻¹) ^ (j * k) := by
  classical
  obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_prime_pow_complexPadic (p := p) k
  have hω0 : ω ≠ 0 := hω.ne_zero (prime_pow_ne_zero k)
  set P := J.image π with hP
  set T := Fintype.piFinset (fun m : Fin h =>
    if m ∈ P then (Finset.univ : Finset (ZMod (p ^ k))) else {0}) with hT
  have hoff : ∀ t ∈ T, ∀ m, m ∉ P → t m = 0 := by
    intro t ht m hm
    have := Fintype.mem_piFinset.1 ht m
    rw [if_neg hm, Finset.mem_singleton] at this
    exact this
  have hvan : ∀ t ∈ T, t ≠ 0 → groupRingEvalAtRoots p (y J) (fun m => ω ^ (t m).val) = 0 := by
    intro t ht ht0
    obtain ⟨m, hm⟩ := Function.ne_iff.1 ht0
    have hmP : m ∈ P := by
      by_contra hn
      exact hm (hoff t ht m hn)
    obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.1 hmP
    have hcard : (J.erase i).card + 1 = j := by rw [Finset.card_erase_add_one hiJ, hJ]
    have htor : ∀ m, (ω ^ (t m).val) ^ (p ^ k) = 1 := by
      intro m
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hr := hrel (J.erase i) hcard _ htor
    have hni : i ∉ J.erase i := Finset.notMem_erase i J
    rw [Finset.sum_eq_single_of_mem i (by simp [hni])] at hr
    · rw [Finset.insert_erase hiJ] at hr
      rcases mul_eq_zero.1 hr with h1 | h1
      · exfalso
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact hε _ _ hni h2
        · unfold contractionCoeffAtRoots at h2
          rcases mul_eq_zero.1 h2 with h3 | h3
          · rcases mul_eq_zero.1 h3 with h4 | h4
            · exact hs i h4
            · exact (Finset.prod_ne_zero_iff.2 fun m _ =>
                pow_ne_zero _ (pow_ne_zero _ hω0)) h4
          · exact hω.pow_ne_one_of_pos_of_lt ((ZMod.val_eq_zero _).not.2 hm) (ZMod.val_lt _)
              (sub_eq_zero.1 h3)
      · exact h1
    · intro i' hi' hne
      have hi'J : i' ∉ J := by
        intro hc
        exact (Finset.mem_sdiff.1 hi').2 (Finset.mem_erase.2 ⟨hne, hc⟩)
      have hπ : π i' ∉ P := by
        intro hc
        obtain ⟨i'', hi'', he⟩ := Finset.mem_image.1 hc
        exact hi'J (π.injective he ▸ hi'')
      have h0 := hoff t ht _ hπ
      unfold contractionCoeffAtRoots
      simp only [h0, ZMod.val_zero, pow_zero, sub_self, mul_zero, zero_mul]
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hy J 0)
  have hsum1 : ∑ t ∈ T, groupRingEvalAtRoots p (y J) (fun m => ω ^ (t m).val) = ∑ a, y J a := by
    have h0T : (0 : Fin h → ZMod (p ^ k)) ∈ T :=
      Fintype.mem_piFinset.2 fun m => by split_ifs <;> simp
    rw [Finset.sum_eq_single_of_mem 0 h0T (fun t ht hne => hvan t ht hne)]
    unfold groupRingEvalAtRoots
    simp
  have hsum2 : ∑ t ∈ T, groupRingEvalAtRoots p (y J) (fun m => ω ^ (t m).val) =
      ((p ^ k : ℕ) : ℂ_[p]) ^ j * ∑ a, (if ∀ m ∈ P, a m = 0 then y J a else 0) := by
    simp only [groupRingEvalAtRoots_pt hω]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
    have hprod : ∑ t ∈ T, ∏ m, rootOfUnityChar ω (t m * a m) =
        ∏ m, ∑ x ∈ (if m ∈ P then (Finset.univ : Finset (ZMod (p ^ k))) else {0}),
          rootOfUnityChar ω (x * a m) := by
      rw [Finset.prod_univ_sum]
    rw [hprod]
    have hfac : ∀ m, ∑ x ∈ (if m ∈ P then (Finset.univ : Finset (ZMod (p ^ k))) else {0}),
        rootOfUnityChar ω (x * a m) =
          if m ∈ P then (if a m = 0 then ((p ^ k : ℕ) : ℂ_[p]) else 0) else 1 := by
      intro m
      by_cases h1 : m ∈ P
      · rw [if_pos h1, if_pos h1, ← sum_rootOfUnityChar_mul hω (a m)]
        exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]
      · rw [if_neg h1, if_neg h1, Finset.sum_singleton, zero_mul, rootOfUnityChar_zero hω]
    simp only [hfac]
    rw [Fintype.prod_ite_mem, Finset.prod_ite_zero, Finset.prod_const,
      Finset.card_image_of_injective _ π.injective, hJ]
    split_ifs <;> ring
  have hkey : ∑ a, y J a =
      ((p ^ k : ℕ) : ℂ_[p]) ^ j * ∑ a, (if ∀ m ∈ P, a m = 0 then y J a else 0) := by
    rw [← hsum1, hsum2]
  rw [hkey, norm_mul, Nat.cast_pow, ← pow_mul, norm_pow, complexPadic_norm_p, mul_comm k j, mul_comm B]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun a _ => ?_
  split_ifs
  · exact hy J a
  · simpa using hB0

theorem augmentationBoundAtTorsionPoints_holds : augmentationBoundAtTorsionPoints p :=
  fun _ _ _ y B s q π ε hs hε hy hrel J hJ => norm_sum_coeff_le_of_contraction_eq_zero y B s q π ε hs hε hy hrel J hJ


end

end AbsoluteGrothendieck.SenOperatorDepthTwo.K
