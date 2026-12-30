import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.EigenCharacter

noncomputable section
namespace ProPGrothendieck.SO.G
open Finset AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
open scoped Classical
variable {K : Type} [NormedField K]
def sen_S (O : Finset K) (n : ℕ) : K := ∑ v ∈ O, v ^ n / ∏ t ∈ O.erase v, (v - t)
theorem sen_S1 {O : Finset K} (h : O.Nonempty) {n} (l : n < #O) : sen_S O n = if #O - 1 = n then 1 else 0 := by
  have := Lagrange.coeff_eq_sum (s := O) (v := id) (Set.injOn_id _) (P := Polynomial.X ^ n) (by rw [Polynomial.degree_X_pow]; exact_mod_cast l)
  rw [Polynomial.coeff_X_pow] at this
  simpa [sen_S] using this.symm
variable [IsUltrametricDist K]
theorem sen_S2 {r : ℝ} (r0 : 0 ≤ r) (n : ℕ) (O : Finset K) (b : ∀ v ∈ O, ‖v‖ ≤ r) : ‖sen_S O n‖ * r ^ #O ≤ r ^ (n + 1) := by
  induction n generalizing O with
  | zero =>
    rcases O.eq_empty_or_nonempty with rfl | h
    · simpa [sen_S]
    rw [sen_S1 h h.card_pos]
    split_ifs with e
    · rw [show #O = 0 + 1 by have := h.card_pos; omega]; simp
    · simpa
  | succ n ih =>
    rcases O.eq_empty_or_nonempty with rfl | ⟨a, h⟩
    · simpa [sen_S] using pow_nonneg r0 _
    have e : sen_S O (n + 1) = a * sen_S O n + sen_S (O.erase a) n := by
      rw [← sub_eq_iff_eq_add', sen_S, sen_S, sen_S, mul_sum, ← sum_sub_distrib, ← add_sum_erase _ _ h, pow_succ', mul_div_assoc, sub_self, zero_add]
      refine sum_congr rfl fun v m => ?_
      have := sub_ne_zero.2 (ne_of_mem_erase m)
      rw [← mul_prod_erase (O.erase v) _ (mem_erase.2 ⟨(ne_of_mem_erase m).symm, h⟩), erase_right_comm]
      field_simp
      ring
    have i := ih (O.erase a) fun v m => b v (mem_of_mem_erase m)
    rw [e]
    refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg r0 _)).trans ?_
    rw [max_mul_of_nonneg _ _ (pow_nonneg r0 _), norm_mul, mul_assoc, pow_succ' r (n + 1)]
    refine max_le (mul_le_mul (b a h) (ih O b) (by positivity) r0) ?_
    rw [← card_erase_add_one h, pow_succ', mul_left_comm]
    exact mul_le_mul_of_nonneg_left i r0
theorem norm_le_of_approx_norm_le (F : Subfield K) (φ : K →+ K) {c r t : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (t0 : 0 ≤ t) (h : ∀ y, ‖φ y‖ ≤ c * ‖y‖) (k : ∀ y ∈ F, ∃ m ∈ F, ‖y - m‖ ≤ r * ‖y‖ ∧ ‖φ m‖ ≤ t * ‖m‖) {y} (m : y ∈ F) : ‖φ y‖ ≤ t * ‖y‖ := by
  have : ∀ n : ℕ, ∀ y ∈ F, ‖φ y‖ ≤ max t (c * r ^ n) * ‖y‖ := fun n => by
    induction n with
    | zero => exact fun y _ => (h y).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))
    | succ n ih =>
      intro y m
      obtain ⟨a, l, i, j⟩ := k y m
      have y0 := norm_nonneg y
      have i' : ‖y - a‖ ≤ ‖y‖ := i.trans (mul_le_of_le_one_left y0 r1.le)
      rw [← add_sub_cancel a y, map_add, add_sub_cancel]
      refine adm_add_le (j.trans (mul_le_mul (le_max_left _ _) (by simpa using adm_sub_le le_rfl i') (norm_nonneg _) (le_max_of_le_left t0))) ((ih _ (sub_mem m l)).trans ((mul_le_mul_of_nonneg_left i (le_max_of_le_left t0)).trans ?_))
      rw [← mul_assoc, max_mul_of_nonneg _ _ r0, mul_assoc c, ← pow_succ]
      exact mul_le_mul_of_nonneg_right (max_le_max_right _ (mul_le_of_le_one_right t0 r1.le)) y0
  have l := ((tendsto_const_nhds (x := t)).max ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul c)).mul_const ‖y‖
  rw [mul_zero, max_eq_left t0] at l
  exact ge_of_tendsto' l fun n => this n y m
def sen_U (F : Subfield K) (π : K) : Prop := π ∈ F ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n
omit [IsUltrametricDist K] in
theorem sen_ap {F L : Subfield K} {π : K} (u : sen_U F π) (l : L ≤ F) (res : ∀ z : K, ‖z‖ = 1 → ∃ a ∈ L, ‖z - a‖ < 1) {x ν y : K} (mx : x ∈ F) (mν : ν ∈ L) (my : y ∈ F) (e : y ≠ 0 → ‖y‖ = ‖x‖ * ‖ν‖) :
    ∃ a ∈ L, ‖y - a * x‖ ≤ ‖π‖ * ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | n
  · exact ⟨0, zero_mem _, by simp⟩
  replace e := e n
  rw [← norm_mul] at e
  have n' : x * ν ≠ 0 := norm_ne_zero_iff.1 (e ▸ norm_ne_zero_iff.2 n)
  obtain ⟨a, m, k⟩ := res (y / (x * ν)) (by rw [norm_div, ← e, div_self (norm_ne_zero_iff.2 n)])
  refine ⟨a * ν, mul_mem m mν, ?_⟩
  rw [show y - a * ν * x = (y / (x * ν) - a) * (x * ν) by rw [sub_mul, div_mul_cancel₀ _ n']; ring, norm_mul, ← e]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases eq_or_ne (y / (x * ν) - a) 0 with z | z
  · rw [z, norm_zero]; exact u.2.1.le
  obtain ⟨j, e⟩ := u.2.2.2 _ (sub_mem (div_mem my (mul_mem mx (l mν))) (l m)) z
  rw [e] at k ⊢
  simpa using zpow_le_zpow_right_of_le_one₀ u.2.1 u.2.2.1.le (show (1 : ℤ) ≤ j from (zpow_lt_one_iff_right_of_lt_one₀ u.2.1 u.2.2.1).1 k)
def sen_w (O : Finset K) (x : K) : K := x ^ (#O - 1) / ∏ t ∈ O.erase x, (x - t)
variable {Γ : Type} [Group Γ] [MulSemiringAction Γ K]
omit [IsUltrametricDist K] in
theorem smul_orbit_expression_of_stable_via_sen {O : Finset K} (g : Γ) (h : ∀ v ∈ O, g • v ∈ O) (x : K) : g • sen_w O x = sen_w O (g • x) := by
  have e : O.image (g • ·) = O := eq_of_subset_of_card_le (image_subset_iff.2 h) (card_image_of_injective _ (MulAction.injective g)).ge
  rw [sen_w, sen_w, smul_div₀', smul_pow', smul_prod']
  congr 1
  conv_rhs => rw [← e, ← image_erase (MulAction.injective g), prod_image (MulAction.injective g).injOn]
  exact prod_congr rfl fun _ _ => smul_sub ..
theorem sen_E (iso : ∀ (g : Γ) (y : K), ‖g • y‖ = ‖y‖) {ι : Type} (S : Finset ι) (σ : ι → Γ) {x : K} (x0 : x ≠ 0) {O : Finset K} (e : O = S.image (σ · • x)) (inj : Set.InjOn (σ · • x) S) (m : x ∈ O)
    (st : ∀ i ∈ S, ∀ v ∈ O, σ i • v ∈ O) {F : Subfield K} (mw : sen_w O x ∈ F) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (ap : ∀ y ∈ F, ∃ (a : K) (n : ℕ), a * x ^ n ∈ F ∧ (∀ i ∈ S, σ i • a = a) ∧ ‖y - a * x ^ n‖ ≤ r * ‖y‖) :
    ∑ i ∈ S, σ i • sen_w O x = 1 ∧ ‖sen_w O x‖ * ∏ t ∈ O.erase x, ‖x - t‖ / ‖x‖ = 1 ∧ ∀ y ∈ F, ‖∑ i ∈ S, σ i • y‖ ≤ (∏ t ∈ O.erase x, ‖x - t‖ / ‖x‖) * ‖y‖ := by
  have c := card_pos.2 ⟨x, m⟩
  have s : ∀ n, ∑ i ∈ S, σ i • (sen_w O x * x ^ n) = sen_S O (#O - 1 + n) := fun n => by
    rw [sen_S]
    conv_rhs => rw [e, sum_image inj, ← e]
    exact sum_congr rfl fun i l => by rw [smul_mul', smul_orbit_expression_of_stable_via_sen _ (st i l), smul_pow', sen_w, pow_add, div_mul_eq_mul_div]
  have x1 := norm_pos_iff.2 x0
  have w : ‖sen_w O x‖ * ∏ t ∈ O.erase x, ‖x - t‖ / ‖x‖ = 1 := by
    have : ∏ t ∈ O.erase x, ‖x - t‖ ≠ 0 := prod_ne_zero_iff.2 fun t l => norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_of_mem_erase l).symm)
    rw [sen_w, norm_div, norm_prod, prod_div_distrib, prod_const, card_erase_of_mem m, norm_pow]
    field_simp
  refine ⟨by simpa [sen_S1 ⟨x, m⟩ (Nat.sub_one_lt c.ne')] using s 0, w, fun y l => ?_⟩
  have w0 : sen_w O x ≠ 0 := fun z => by simp [z] at w
  have := norm_le_of_approx_norm_le F (∑ i ∈ S, (DistribSMul.toAddMonoidHom K (σ i)).comp (.mulLeft (sen_w O x))) (c := ‖sen_w O x‖) r0 r1 zero_le_one (fun y => ?_) (fun y l => ?_) (div_mem l mw)
  · rw [norm_div, one_mul, div_eq_mul_inv ‖y‖, inv_eq_of_mul_eq_one_right w, mul_comm] at this
    simpa [mul_div_cancel₀ _ w0] using this
  · rw [AddMonoidHom.finsetSum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by simp [iso]
  obtain ⟨a, n, k1, k2, k3⟩ := ap y l
  refine ⟨_, k1, k3, ?_⟩
  have := sen_S2 x1.le (#O - 1 + n) O fun v l => by obtain ⟨i, -, rfl⟩ := mem_image.1 (e ▸ l); exact (iso _ _).le
  rw [show #O - 1 + n + 1 = n + #O by omega, pow_add, mul_le_mul_iff_left₀ (pow_pos x1 _), ← s] at this
  rw [AddMonoidHom.finsetSum_apply, sum_congr rfl (g := fun i => a * σ i • (sen_w O x * x ^ n)) fun i l => by simp [k2 i l, mul_left_comm], ← mul_sum, norm_mul, norm_mul, norm_pow, one_mul]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
end ProPGrothendieck.SO.G
