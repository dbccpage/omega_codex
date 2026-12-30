import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.DiscSurjectivity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Regularity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.PolePreservation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientMap
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6fB
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

theorem boundedLaurentRing_norm_one_le (L' : Lr r S K) : ‖(1 : K)‖ ≤ 1 :=
  norm_le_of_laurentCoeff_le L' zero_le_one (fun j i => by rw [laurentCoeff_one₂]; split_ifs <;> simp)

theorem boundedLaurentRing_norm_pow_le_one (L' : Lr r S K) {U : K} (hU : ‖U‖ ≤ 1) (n : ℕ) : ‖U ^ n‖ ≤ 1 := by
  induction n with
  | zero => rw [pow_zero]; exact boundedLaurentRing_norm_one_le L'
  | succ n ih => rw [pow_succ]; exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg U) hU)

theorem exists_const_coeff_bound_lt_one {U : K} (h0 : ∀ j, ‖L.co U j 0‖ < 1) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ j, ‖L.co U j 0‖ ≤ c := by
  obtain ⟨j0, -, hj0⟩ := Finset.univ.exists_max_image (fun j => ‖L.co U j 0‖) Finset.univ_nonempty
  exact ⟨max ‖L.co U j0 0‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt (h0 j0) (by norm_num),
    fun j => le_max_of_le_left (hj0 j (Finset.mem_univ _))⟩

theorem hasGeometricCoeffBound_one_of_constCoeff_le {U : K} {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hU0 : ∀ j m, m < 0 → L.co U j m = 0)
    (hu : ∀ j m, ‖L.co U j m‖ ≤ 1) (hc0 : ∀ j, ‖L.co U j 0‖ ≤ c) : HasGeometricCoeffBound L c U 1 := by
  intro j m
  rcases lt_trichotomy m 0 with hm | hm | hm
  · rw [hU0 j m hm, norm_zero]; exact zpow_nonneg hc.le _
  · subst hm; simpa using hc0 j
  · exact (hu j m).trans (one_le_zpow_of_nonpos₀ hc hc1.le (by omega))

theorem hasGeometricCoeffBound_pow_of_one {U : K} {c : ℝ} (hc : 0 < c) (hW : HasGeometricCoeffBound L c U 1) (n : ℕ) : HasGeometricCoeffBound L c (U ^ n) n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; exact hasGeometricCoeffBound_one L hc
  | succ n ih => rw [pow_succ, Nat.cast_succ]; exact hasGeometricCoeffBound_mul L hc ih hW

theorem disc_eval_pow {U : K} (hU0 : ∀ j m, m < 0 → L.co U j m = 0) (i : Fin (r + 1)) {x : S} (hx : ‖x‖ < 1) (n : ℕ) :
    po (L.co (U ^ n)) = 0 ∧ L.ev (U ^ n) i x = (L.ev U i x) ^ n := by
  induction n with
  | zero =>
    refine ⟨funext fun p => ?_, ?_⟩
    · unfold po; rw [pow_zero, laurentCoeff_one₂, if_neg (by omega)]; rfl
    · rw [pow_zero, pow_zero]
      unfold Lr.ev
      rw [tsum_eq_single 0 (fun n hn => by rw [laurentCoeff_one₂, if_neg (by exact_mod_cast hn), zero_mul])]
      simp [laurentCoeff_one₂]
  | succ n ih =>
    have hpoU : po (L.co U) = 0 := funext fun p => by unfold po; exact hU0 _ _ (by omega)
    obtain ⟨h1, h2⟩ := (L1_holds r S K L).2.2.1 (U ^ n) U i x ih.1 hpoU hx
    rw [pow_succ, pow_succ, h2, ih.2]
    exact ⟨h1, rfl⟩

theorem discEval_substitution (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hz : ∀ x d m, HasSum (fun n : ℤ => L.co x (π d) n * L.co ((U ^ n : Kˣ) : K) d m) (L.co (ζ x) d m))
    (hU0 : ∀ j m, m < 0 → L.co (U : K) j m = 0) (hu : ∀ j m, ‖L.co (U : K) j m‖ ≤ 1) (h0 : ∀ j, ‖L.co (U : K) j 0‖ < 1)
    (i : Fin (r + 1)) {g : K} (hg : ∀ n, n < 0 → L.co g (π i) n = 0) (hgb : ∀ n, ‖L.co g (π i) n‖ ≤ 1)
    {x : S} (hx : ‖x‖ < 1) : L.ev (ζ g) i x = L.ev g (π i) (L.ev (U : K) i x) := by
  obtain ⟨c, hc, hc1, hc0⟩ := exists_const_coeff_bound_lt_one L h0
  have hWt := hasGeometricCoeffBound_pow_of_one L hc (hasGeometricCoeffBound_one_of_constCoeff_le L hc hc1 hU0 hu hc0)
  have hUn : ‖(U : K)‖ ≤ 1 := norm_le_of_laurentCoeff_le L zero_le_one hu
  have hUnm : ∀ n m : ℕ, ‖L.co ((U : K) ^ n) i m‖ ≤ 1 := fun n m => (norm_laurentCoeff_le₂ L _ i m).trans (boundedLaurentRing_norm_pow_le_one L hUn n)
  set w := L.ev (U : K) i x with hw
  set d := max c ‖x‖ with hd
  have hd0 : 0 ≤ d := le_max_of_le_left hc.le
  have hd1 : d < 1 := max_lt hc1 hx
  let G : ℕ × ℕ → S := fun p => L.co g (π i) p.1 * L.co ((U : K) ^ p.1) i p.2 * x ^ p.2
  have hbound : ∀ n m : ℕ, ‖G (n, m)‖ ≤ d ^ (max n m) := by
    intro n m
    simp only [G]
    rw [norm_mul, norm_mul, norm_pow]
    rcases le_or_gt n m with h | h
    · rw [max_eq_right h]
      calc ‖L.co g (π i) n‖ * ‖L.co ((U : K) ^ n) i m‖ * ‖x‖ ^ m ≤ 1 * 1 * ‖x‖ ^ m := by
            gcongr
            · exact hgb _
            · exact hUnm n m
        _ ≤ d ^ m := by rw [one_mul, one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    · rw [max_eq_left h.le]
      have hW : ‖L.co ((U : K) ^ n) i m‖ ≤ c ^ (n - m) := by
        have := hWt n i m
        rwa [← Nat.cast_sub h.le, zpow_natCast] at this
      calc ‖L.co g (π i) n‖ * ‖L.co ((U : K) ^ n) i m‖ * ‖x‖ ^ m ≤ 1 * c ^ (n - m) * ‖x‖ ^ m := by
            gcongr
            exact hgb _
        _ ≤ d ^ (n - m) * d ^ m := by
            rw [one_mul]
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = d ^ n := by rw [← pow_add, Nat.sub_add_cancel h.le]
  have hG : Tendsto G cofinite (𝓝 0) := by
    refine fin_tend (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hd1
    refine (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).finite_toSet.subset (fun p hp => ?_)
    simp only [Set.mem_setOf_eq] at hp
    have hmax : max p.1 p.2 ≤ N := by
      by_contra hcon
      push Not at hcon
      have := (hbound p.1 p.2).trans (pow_le_pow_of_le_one hd0 hd1.le hcon.le)
      linarith
    rw [max_le_iff] at hmax
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by omega, by omega⟩
  have hR : ∀ n : ℕ, HasSum (fun m => G (n, m)) (L.co g (π i) n * w ^ n) := by
    intro n
    have hs : Summable (fun m : ℕ => L.co ((U : K) ^ n) i m * x ^ m) := by
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
      rw [Nat.cofinite_eq_atTop]
      exact squeeze_zero_norm (fun m => by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hUnm n m))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx)
    have e : (fun m : ℕ => G (n, m)) = fun m : ℕ => L.co g (π i) n * (L.co ((U : K) ^ n) i m * x ^ m) := by
      funext m; simp only [G]; ring
    rw [e, hw, ← (disc_eval_pow L hU0 i hx n).2]
    exact hs.hasSum.mul_left _
  have hC : ∀ m : ℕ, HasSum (fun n => G (n, m)) (L.co (ζ g) i m * x ^ m) := by
    intro m
    have h' : HasSum (fun n : ℕ => L.co g (π i) n * L.co ((U ^ (n : ℤ) : Kˣ) : K) i m) (L.co (ζ g) i m) := by
      refine (Function.Injective.hasSum_iff (f := fun n : ℤ => L.co g (π i) n * L.co ((U ^ n : Kˣ) : K) i m)
        Nat.cast_injective (fun n hn => ?_)).2 (hz g i m)
      have hn0 : n < 0 := by
        by_contra h'
        push Not at h'
        exact hn ⟨n.toNat, Int.toNat_of_nonneg h'⟩
      simp only [hg n hn0, zero_mul]
    have e : (fun n : ℕ => G (n, m)) = fun n : ℕ => (L.co g (π i) n * L.co ((U ^ (n : ℤ) : Kˣ) : K) i m) * x ^ m := by
      funext n; simp only [G, val_units_zpow_natCast]
    rw [e]
    exact h'.mul_right _
  obtain ⟨s, hs1, hs2⟩ := fubini_exists_hasSum_rows_and_columns G hG _ _ hR hC
  unfold Lr.ev
  rw [hs2.tsum_eq, hs1.tsum_eq]

end O6fB
end PadicSections.G.LocalCurveModels
