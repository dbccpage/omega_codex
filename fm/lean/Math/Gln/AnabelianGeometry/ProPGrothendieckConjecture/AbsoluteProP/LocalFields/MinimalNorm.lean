import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_galois_apply_eq (g : G0 p) (z : Qb p) : ‖g z‖ = ‖z‖ := (spectralNorm_eq_of_equiv g z).symm
theorem n2_add {x y : Qb p} {c : ℝ} (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x + y‖ < c := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt a b)
theorem n2_root (l1 : L1) {A B a : Qb p} (a0 : a ≠ 0) (hA : ‖A‖ = ‖a‖) (hB : ‖B‖ ≤ ‖a‖) : ∃ ζ : Qb p, IsFixedBySubgroup₅ (PadicInertiaSubgroup₂ p) ζ ∧ ‖ζ‖ ≤ 1 ∧ ‖ζ * B + ζ ^ p * A - a‖ < ‖a‖ := by
  have ap := norm_pos_iff.2 a0
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (C A * X ^ p + C B * X - C a) fun h => by
    have := coeff_eq_zero_of_degree_lt (n := p) (h.trans_lt (by exact_mod_cast hp.out.pos))
    simp [coeff_X, coeff_C, hp.out.ne_zero, hp.out.ne_one.symm] at this
    simp [this, eq_comm, a0] at hA
  replace ht : a = t * B + t ^ p * A := by
    simp only [IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at ht
    linear_combination -ht
  have m : ∀ x y : Qb p, ‖x‖ < 1 → ‖y‖ ≤ ‖a‖ → ‖x * y‖ < ‖a‖ := fun x y u v => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left v (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left ap u)
  have t1 : ‖t‖ = 1 := by
    rcases lt_trichotomy ‖t‖ 1 with h | h | h
    · have := n2_add (m t B h hB) (m (t ^ p) A (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h hp.out.ne_zero) hA.le)
      exact absurd (ht ▸ this) (lt_irrefl _)
    · exact h
    · have l : ‖t‖ * ‖a‖ < ‖t ^ p * A‖ := by
        rw [norm_mul, norm_pow, hA]
        exact mul_lt_mul_of_pos_right (lt_self_pow₀ h hp.out.one_lt) ap
      have := n2_add (x := a) (y := -(t * B)) ((lt_mul_of_one_lt_left ap h).trans l)
        (by rw [norm_neg, norm_mul t]; exact (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_lt l)
      exact absurd this (by rw [show a + -(t * B) = t ^ p * A by linear_combination ht]; exact lt_irrefl _)
  obtain ⟨ζ, ⟨z1, z2⟩, -⟩ := (l1 p).2.1 t t1
  rw [norm_sub_rev] at z2
  have z3 : ‖ζ‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max t (ζ - t)).trans (max_le t1.le z2.le)
  have z4 : ∀ k, ‖ζ ^ k - t ^ k‖ < 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ζ ^ (k + 1) - t ^ (k + 1) = ζ * (ζ ^ k - t ^ k) + t ^ k * (ζ - t) by ring]
      refine n2_add ?_ (by simpa [t1] using z2)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) z3).trans_lt ih
  refine ⟨ζ, fun g o => (mem_fixingSubgroup_iff _).1 o ζ z1, z3, ?_⟩
  rw [show ζ * B + ζ ^ p * A - a = (ζ - t) * B + (ζ ^ p - t ^ p) * A by linear_combination -ht]
  exact n2_add (m _ _ z2 hB) (m _ _ (z4 p) hA.le)
theorem n2_min {H : Subgroup (G0 p)} {π : Qb p} (u : IsUniformizerOfFixedField H π) {S : Set (Qb p)} {c : ℝ} (c0 : 0 < c) (h : ∀ x ∈ S, IsFixedBySubgroup₅ H x ∧ c ≤ ‖x‖) (n : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ ‖y‖ := by
  have r0 := norm_pos_iff.2 u.2.1
  have e : ∀ x ∈ S, ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := fun x m => u.2.2.2 x (norm_pos_iff.1 (c0.trans_le (h x m).2)) (h x m).1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one c0 u.2.2.1
  obtain ⟨k, ⟨x, m, o⟩, q⟩ := Int.exists_greatest_of_bdd (P := fun k => ∃ x ∈ S, ‖x‖ = ‖π‖ ^ k) ⟨N, fun k ⟨x, m, o⟩ =>
    (zpow_le_zpow_iff_right_of_lt_one₀ r0 u.2.2.1).1 (by rw [zpow_natCast, ← o]; exact hN.le.trans (h x m).2)⟩
    (n.elim fun x m => (e x m).imp fun k o => ⟨x, m, o⟩)
  refine ⟨x, m, fun y l => ?_⟩
  obtain ⟨j, o'⟩ := e y l
  rw [o, o']
  exact zpow_le_zpow_right_of_le_one₀ r0 u.2.2.1.le (q j ⟨y, l, o'⟩)
omit hp in
theorem n2_of (l1 : L1) (l2 : L2) (tr : InertiaUniformizerNormPower) (n1 : N1) : N2 := by
  intro p hp G oG G' le oG' σ hσ _ nm ix a a0 fa a1
  obtain ⟨π, -, u⟩ := l2 p G oG
  obtain ⟨π', -, u'⟩ := l2 p G' oG'
  have e := tr p G oG G' le oG' π π' u u'
  rw [ix] at e
  have ap := norm_pos_iff.2 a0
  have lJ : G' ⊓ PadicInertiaSubgroup₂ p ≤ G ⊓ PadicInertiaSubgroup₂ p := inf_le_inf_right _ le
  let M := IntermediateField.fixedField (G' ⊓ PadicInertiaSubgroup₂ p)
  have mM : ∀ x, x ∈ M ↔ IsFixedBySubgroup₅ (G' ⊓ PadicInertiaSubgroup₂ p) x := fun x => IntermediateField.mem_fixedField_iff _ x
  have sp : ∀ x ∈ M, (σ ^ p) x = x := fun x m => (mM x).1 m _ (by
    have := ((G' ⊓ PadicInertiaSubgroup₂ p).subgroupOf (G ⊓ PadicInertiaSubgroup₂ p)).pow_index_mem ⟨σ, hσ⟩
    rwa [show ((G' ⊓ PadicInertiaSubgroup₂ p).subgroupOf (G ⊓ PadicInertiaSubgroup₂ p)).index = p from ix] at this)
  have sM : ∀ (i : ℕ) x, x ∈ M → (σ ^ i) x ∈ M := fun i x m => (mM _).2 fun g o =>
    (σ ^ i).symm_apply_eq.1 ((mM x).1 m _ (nm.conj_mem' ⟨g, lJ o⟩ o ⟨σ ^ i, pow_mem hσ i⟩))
  have it : ∀ (i : ℕ) c, σ c = c → (σ ^ i) c = c := fun i c h => by
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed h i
  let T : Qb p → Qb p := fun x => ∑ i ∈ range p, (σ ^ i) x
  let N : Qb p → Qb p := fun x => ∏ i ∈ range p, (σ ^ i) x
  have Tl : ∀ c x, σ c = c → T (c * x) = c * T x := fun c x h => by simp only [T, map_mul, it _ c h, mul_sum]
  have Nl : ∀ c x, σ c = c → N (c * x) = c ^ p * N x := fun c x h => by simp only [N, map_mul, it _ c h, prod_mul_distrib, prod_const, card_range]
  have Nn : ∀ x, ‖N x‖ = ‖x‖ ^ p := fun x => by simp only [N, norm_prod, norm_galois_apply_eq, prod_const, card_range]
  have Tn : ∀ x, ‖T x‖ ≤ ‖x‖ := fun x => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => (norm_galois_apply_eq _ _).le
  have Ts : ∀ x ∈ M, σ (T x) = T x := fun x m => by
    have := (sum_range_succ' (fun i => (σ ^ i) x) p).symm.trans (sum_range_succ _ _)
    rw [sp x m, pow_zero, AlgEquiv.one_apply, add_left_inj] at this
    simpa only [T, map_sum, pow_succ', AlgEquiv.mul_apply] using this
  have aM : a ∈ M := (mM a).2 fun g o => fa g (lJ o)
  have sc : ∀ y ∈ M, T y ≠ 0 → a / T y * y ∈ {x ∈ M | T x = a} := fun y m o =>
    ⟨mul_mem (div_mem aM (sum_mem fun i _ => sM i y m)) m, by rw [Tl _ _ (by rw [map_div₀, fa σ hσ, Ts y m]), div_mul_cancel₀ _ o]⟩
  obtain ⟨x, ⟨xM, xT⟩, mn⟩ := n2_min u' (S := {x ∈ M | T x = a}) ap (fun x o => ⟨(mM x).1 o.1, o.2 ▸ Tn x⟩)
    ⟨_, sc 1 (one_mem _) (by simp [T, hp.out.ne_zero])⟩
  have xp : 0 < ‖x‖ := ap.trans_le (xT ▸ Tn x)
  have bd : ∀ y ∈ M, ‖x‖ * ‖T y‖ ≤ ‖y‖ * ‖a‖ := fun y m => by
    by_cases o : T y = 0
    · rw [o, norm_zero, mul_zero]; positivity
    have := mn _ (sc y m o)
    rwa [norm_mul, norm_div, div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 o), mul_comm ‖a‖] at this
  have fin : ∀ z ∈ M, ‖z‖ ^ p ≤ ‖a‖ → ‖z‖ ≤ ‖x‖ → ‖T z + N z - a‖ < ‖a‖ → ∃ x, IsFixedBySubgroup₅ (G' ⊓ PadicInertiaSubgroup₂ p) x ∧ ‖N x - (1 + a)‖ < ‖a‖ := fun z m h1 h2 h3 => by
    have z1 : ‖z‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (h1.trans_lt a1)
    obtain ⟨y, y1, y2, y3⟩ := n1 p σ z (sp z m) z1.le
    have yM : y ∈ M := (Subring.closure_le (t := M.toSubfield.toSubring)).2 (by rintro _ ⟨i, rfl⟩; exact sM i z m) y1
    have yx : ‖y‖ < ‖x‖ := y2.trans_lt (by nlinarith [norm_nonneg z])
    refine ⟨1 + z, (mM _).1 (add_mem (one_mem _) m), ?_⟩
    rw [show N (1 + z) - (1 + a) = (T z + N z - a) + T y by simp only [N, T, y3, map_add _ z y, sum_add_distrib]; ring]
    exact n2_add h3 (lt_of_mul_lt_mul_left ((bd y yM).trans_lt (mul_lt_mul_of_pos_right yx ap)) xp.le)
  rcases lt_or_ge (‖x‖ ^ p) ‖a‖ with h | h
  · exact fin x xM h.le le_rfl (by rwa [xT, add_sub_cancel_left, Nn])
  obtain ⟨i, hi⟩ := u.2.2.2 a a0 fa
  have w1 : ‖π' ^ i‖ ^ p = ‖a‖ := by rw [hi, e, norm_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have wM : π' ^ i ∈ M := zpow_mem ((mM _).2 u'.1) i
  generalize π' ^ i = w at w1 wM
  have w2 : ‖w‖ ≤ ‖x‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp.out.ne_zero).1 (w1 ▸ h)
  obtain ⟨ζ, z1, z2, z3⟩ := n2_root l1 a0 ((Nn w).trans w1) (le_of_mul_le_mul_left ((bd w wM).trans (mul_le_mul_of_nonneg_right w2 ap.le)) xp)
  have z4 : ‖ζ * w‖ ≤ ‖w‖ := (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) z2)
  refine fin (ζ * w) (mul_mem ((mM ζ).2 fun g o => z1 g o.2) wM) (w1 ▸ pow_le_pow_left₀ (norm_nonneg _) z4 p) (z4.trans w2) ?_
  rwa [Tl _ _ (z1 σ hσ.2), Nl _ _ (z1 σ hσ.2)]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
