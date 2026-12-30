import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Topology PowerSeries IsUltrametricDist
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {r R A B : ℝ} {a b : K⟦X⟧}
def kuB (r A : ℝ) (a : K⟦X⟧) : Prop := ∀ n, ‖coeff n a‖ * r ^ n ≤ A
theorem boundedOnDisc_mul (r0 : 0 < r) (u : kuB r A a) (v : kuB r B b) : kuB r (A * B) (a * b) := fun n => by
  obtain ⟨⟨i, j⟩, m, l⟩ := exists_norm_finsetSum_le_of_nonempty (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩ fun x => coeff x.1 a * coeff x.2 b
  rw [coeff_mul]
  refine (mul_le_mul_of_nonneg_right l (by positivity)).trans ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (u i) (v j) (by positivity) (le_trans (by positivity) (u 0))
theorem boundedOnDisc_add (r0 : 0 < r) (u : kuB r A a) (v : kuB r B b) : kuB r (max A B) (a + b) := fun n => by
  rw [map_add]
  refine (mul_le_mul_of_nonneg_right (norm_add_le_max _ _) (by positivity)).trans ?_
  rw [max_mul_of_nonneg _ _ (by positivity)]
  exact max_le_max (u n) (v n)
theorem boundedOnDisc_sub (r0 : 0 < r) (u : kuB r A a) (v : kuB r B b) : kuB r (max A B) (a - b) := sub_eq_add_neg a b ▸ boundedOnDisc_add r0 u fun n => by simpa using v n
omit [IsUltrametricDist K] in
theorem boundedOnDisc_smul (c : K) (u : kuB r A a) : kuB r (‖c‖ * A) (c • a) := fun n => by
  rw [map_smul, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (u n) (norm_nonneg _)
theorem boundedOnDisc_derivative (r0 : 0 < r) (u : kuB r A a) : kuB r (A / r) (derivative (R := K) a) := fun n => by
  rw [le_div_iff₀ r0, coeff_derivative, norm_mul, mul_assoc, ← pow_succ, mul_right_comm]
  exact (mul_le_of_le_one_right (by positivity) (by simpa using norm_natCast_le_one K (n + 1))).trans (u _)
omit [IsUltrametricDist K] in
theorem exists_first_largest_term_boundedOnDisc (r0 : 0 < r) (l : r < R) (a0 : a ≠ 0) (u : kuB R A a) : ∃ i, 0 < ‖coeff i a‖ * r ^ i ∧ kuB r (‖coeff i a‖ * r ^ i) a ∧ ∀ k < i, ‖coeff k a‖ * r ^ k < ‖coeff i a‖ * r ^ i := by
  classical
  have R0 := r0.trans l
  obtain ⟨m, hm⟩ := not_forall.1 (mt PowerSeries.ext a0)
  have m0 : 0 < ‖coeff m a‖ * r ^ m := mul_pos (norm_pos_iff.2 hm) (pow_pos r0 m)
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos r0 R0).le ((div_lt_one R0).2 l)).const_mul A
  rw [mul_zero, ← Nat.cofinite_eq_atTop] at t
  obtain ⟨i, i1, i2⟩ := Set.exists_max_image {n | ‖coeff m a‖ * r ^ m ≤ ‖coeff n a‖ * r ^ n} (fun n => ‖coeff n a‖ * r ^ n) ((eventually_cofinite.1 (t.eventually_lt_const m0)).subset fun n o => not_lt.2 (le_trans o (by
    rw [show r ^ n = R ^ n * (r / R) ^ n by rw [← mul_pow, mul_div_cancel₀ _ R0.ne'], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (u n) (by positivity)))) ⟨m, by exact le_refl (‖coeff m a‖ * r ^ m)⟩
  have e : ∃ i, kuB r (‖coeff i a‖ * r ^ i) a := ⟨i, fun n => (le_total _ _).elim (i2 n) (le_trans · i1)⟩
  exact ⟨_, m0.trans_le (Nat.find_spec e m), Nat.find_spec e, fun k o => not_le.1 fun q => Nat.find_min e o fun n => (Nat.find_spec e n).trans q⟩
theorem logDeriv_bound_key (r0 : 0 < r) (l : r < R) (a0 : a ≠ 0) (b0 : b ≠ 0) (u : kuB R A a) (v : kuB R B b) {c : K} (e : c • (a * b) = a * derivative (R := K) b - derivative (R := K) a * b) : ‖c‖ * r ≤ 1 := by
  obtain ⟨i, i0, i1, i2⟩ := exists_first_largest_term_boundedOnDisc r0 l a0 u
  obtain ⟨j, j0, j1, j2⟩ := exists_first_largest_term_boundedOnDisc r0 l b0 v
  have w := boundedOnDisc_sub r0 (boundedOnDisc_mul r0 i1 (boundedOnDisc_derivative r0 j1)) (boundedOnDisc_mul r0 (boundedOnDisc_derivative r0 i1) j1) (i + j)
  have q : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), coeff x.1 a * coeff x.2 b‖ < ‖coeff i a * coeff j b‖ := by
    refine lt_of_mul_lt_mul_right ?_ (pow_pos r0 (i + j)).le
    conv_rhs => rw [norm_mul, pow_add, mul_mul_mul_comm]
    rcases ((Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)).eq_empty_or_nonempty with o | o
    · simpa [o] using mul_pos i0 j0
    obtain ⟨⟨k, n⟩, m, l⟩ := exists_norm_finsetSum_le_of_nonempty o fun x => coeff x.1 a * coeff x.2 b
    refine (mul_le_mul_of_nonneg_right l (by positivity)).trans_lt ?_
    simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.mk.injEq] at m
    rw [← m.2, norm_mul, pow_add, mul_mul_mul_comm]
    rcases lt_or_ge k i with s | s
    · exact (mul_le_mul_of_nonneg_left (j1 n) (by positivity)).trans_lt (mul_lt_mul_of_pos_right (i2 k s) j0)
    · exact (mul_le_mul_of_nonneg_right (i1 k) (by positivity)).trans_lt (mul_lt_mul_of_pos_left (j2 n (by omega)) i0)
  rw [← e, map_smul, smul_eq_mul, coeff_mul, ← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl : (i, j) ∈ _), norm_mul, norm_add_eq_max_of_norm_ne_norm q.ne', max_eq_left q.le, norm_mul, mul_assoc, pow_add,
    mul_mul_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, max_self, le_div_iff₀ r0, mul_right_comm] at w
  exact (mul_le_iff_le_one_left (mul_pos i0 j0)).1 w
theorem boundedSeries_main {ι : Type} (r0 : 0 < r) (l : r < R) (x s : ι → K) (e : ι → K⟦X⟧) (he : ∀ t, derivative (R := K) (e t) = x t • e t) (hs : ∀ t u, ‖x t - x u‖ * r ≤ 1 → s t = s u) (S : Finset ι) :
    ∀ a : ι → K⟦X⟧, (∀ t, ∃ M, kuB R M (a t)) → ∑ t ∈ S, e t * a t = 0 → ∑ t ∈ S, s t • (e t * a t) = 0 := by
  classical
  have R0 := r0.trans l
  induction S using Finset.strongInduction with
  | H S ih =>
  intro a bd z
  choose M hM using bd
  have w i (m : i ∈ S) (c : ι → K) : ∑ t ∈ S.erase i, c t • (e t * (a i * (derivative (R := K) (a t) + x t • a t) - (derivative (R := K) (a i) + x i • a i) * a t)) =
      a i * derivative (R := K) (∑ t ∈ S, c t • (e t * a t)) - (derivative (R := K) (a i) + x i • a i) * ∑ t ∈ S, c t • (e t * a t) := by
    rw [Finset.sum_erase _ (by simp [mul_comm]), map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Derivation.map_smul, Derivation.leibniz, he]
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have k i (m : i ∈ S) := (w i m s).symm.trans (ih _ (Finset.erase_ssubset m) _ (fun t => ⟨_, boundedOnDisc_sub R0 (boundedOnDisc_mul R0 (hM i) (boundedOnDisc_add R0 (boundedOnDisc_derivative R0 (hM t)) (boundedOnDisc_smul _ (hM t))))
    (boundedOnDisc_mul R0 (boundedOnDisc_add R0 (boundedOnDisc_derivative R0 (hM i)) (boundedOnDisc_smul _ (hM i))) (hM t))⟩) (by simpa [z] using w i m 1))
  by_contra F
  obtain ⟨i, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero F
  refine F ((Finset.sum_congr rfl fun t o => ?_).trans (Finset.smul_sum.symm.trans ((congrArg (s i • ·) z).trans (smul_zero _))))
  by_cases t0 : a t = 0
  · simp [t0]
  rw [hs t i (logDeriv_bound_key r0 l t0 (fun o => n (by simp [o])) (hM t) (hM i) (mul_right_cancel₀ F ?_))]
  have k1 := k i m
  have k2 := k t o
  generalize ∑ t ∈ S, s t • (e t * a t) = G at k1 k2 ⊢
  simp only [Algebra.smul_def, map_sub] at k1 k2 ⊢
  linear_combination a t * k1 - a i * k2
end
theorem leafTranslationRingHom_holds : LeafTranslationRingHom := by
  intro p _ I _ x s cx hs h
  obtain ⟨δ, d0, hd⟩ := ((show IsLocallyConstant fun t => s (.ofAdd t) from hs).isClopen_fiber 1).compl.isClosed.isCompact.exists_forall_le' (a := 0) cx.norm.continuousOn fun t o => norm_pos_iff.2 (mt (h t) o)
  filter_upwards [eventually_gt_atTop (2 / δ)] with R l a M hM z
  refine boundedSeries_main (by positivity) l x (fun t => s (.ofAdd t)) _ (fun t => PowerSeries.ext fun n => ?_) (fun t u o => ?_) _ a (fun t => ⟨M, hM t⟩) z
  · rw [coeff_derivative, map_smul, coeff_rescale, coeff_rescale, mul_assoc, ← coeff_derivative, derivative_exp, pow_succ', mul_assoc, smul_eq_mul]
  · have : s (.ofAdd (t - u)) = 1 := by_contra fun n => by
      have := hd _ n
      rw [← map_sub, mul_div_assoc', div_le_one d0] at o
      linarith
    rw [← sub_add_cancel t u, ofAdd_add, map_mul, this, one_mul]
theorem leafTranslationRingHom_of_boundedOnDisc : LeafTranslationRingHom := leafTranslationRingHom_holds
end ProPGrothendieck.VirtuallySolubleAction
