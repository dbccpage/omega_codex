import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.EigenCharacter

noncomputable section
namespace ProPGrothendieck.SO.G
open Finset Polynomial AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma
open scoped Classical
variable {K Γ : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K] [Group Γ] [MulSemiringAction Γ K] {p : ℕ}
theorem exists_hasseDeriv_root_near (O : Finset K) (x : K) {q : ℕ} (hq : q < #O) {ε : ℝ} (e0 : 0 ≤ ε) (h : ∀ v ∈ O, ‖v - x‖ ≤ ε) :
    ∃ z ∈ (hasseDeriv q (∏ v ∈ O, (X - C v))).roots, Multiset.card (hasseDeriv q (∏ v ∈ O, (X - C v))).roots = #O - q ∧ ‖((#O).choose q : K)‖ * ‖x - z‖ ^ (#O - q) ≤ ε ^ (#O - q) := by
  set f := ∏ v ∈ O, (X - C v) with hf
  have mo : f.Monic := monic_prod_of_monic _ _ fun v _ => monic_X_sub_C v
  have dg : f.natDegree = #O := natDegree_finsetProd_X_sub_C_eq_card O id
  have ty : taylor x f = ((O.val.map fun a => a - x).map fun b => X - C b).prod := by
    rw [show taylor x f = taylorAlgHom x f from rfl, hf, map_prod, Multiset.map_map]
    exact prod_congr rfl fun a _ => by simp; ring
  have cf := norm_coeff_prod_X_sub_C_le_pow (norm : K → ℝ) norm_zero norm_one.le norm_neg norm_mul_le IsUltrametricDist.norm_add_le_max norm_nonneg e0 (O.val.map fun a => a - x) (by simpa using h) q
  rw [← ty, taylor_coeff, Multiset.card_map, card_val] at cf
  set g := hasseDeriv q f
  have gd : g.natDegree = #O - q := by rw [natDegree_hasseDeriv, dg]
  have gl : g.leadingCoeff = ((#O).choose q : K) := by rw [leadingCoeff, gd, hasseDeriv_coeff, Nat.sub_add_cancel hq.le, ← dg, mo.coeff_natDegree, mul_one]
  have gc : Multiset.card g.roots = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C gc, eval_mul, eval_C, eval_multiset_prod, norm_mul, gl, Multiset.map_map, ← normHom_apply (Multiset.prod _), map_multiset_prod, Multiset.map_map] at cf
  obtain ⟨z, m, k⟩ := exists_min_image g.roots.toFinset (fun z => ‖x - z‖) (Multiset.toFinset_nonempty.2 fun o => by rw [o, Multiset.card_zero] at gc; omega)
  have := pow_card_le_multiset_prod_map g.roots (fun z => ‖x - z‖) (norm_nonneg _) fun w o => k w (Multiset.mem_toFinset.2 o)
  rw [gc, gd] at this
  exact ⟨z, Multiset.mem_toFinset.1 m, gc.trans gd, (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (by simpa using cf)⟩
theorem sen_st (hp : 3 ≤ p) (k d : ℕ) (hd : d ≤ p ^ (k + 1) - p ^ k) : axExponent p d / 2 + ((p ^ (k + 1) - p ^ k : ℕ) : ℝ)⁻¹ ≤ axExponent p (p ^ (k + 1)) / 2 := by
  have l : d < p ^ (k + 1) := by have := pow_pos (show 0 < p by omega) k; have := pow_pos (show 0 < p by omega) (k + 1); omega
  have p3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have t : (0 : ℝ) < p ^ k := by positivity
  have i : 2 / (p : ℝ) ^ k ≤ 2 / (p : ℝ) ^ Nat.log p d := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by linarith) (d.eq_zero_or_pos.elim (fun e => by simp [e]) fun e => Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow e.ne' l)))
  have j : ((p : ℝ) ^ k * (p - 1))⁻¹ ≤ (2 / (p : ℝ) ^ k - 2 / ((p : ℝ) ^ k * p)) / 2 := by
    rw [show (2 / (p : ℝ) ^ k - 2 / ((p : ℝ) ^ k * p)) / 2 = (p - 1) / ((p : ℝ) ^ k * p) by field_simp, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_nonneg t.le (show (0 : ℝ) ≤ (p - 1) * (p - 1) - p by nlinarith)]
  rw [axExponent, axExponent, Nat.log_pow (by omega), Nat.cast_sub (Nat.pow_le_pow_right (by omega) k.le_succ), Nat.cast_pow, Nat.cast_pow, pow_succ, ← mul_sub_one]
  linarith
theorem sen_ax (hp : p.Prime) (p3 : 3 ≤ p) (np : ‖(p : K)‖ = (p : ℝ)⁻¹) (iso : ∀ (g : Γ) (y : K), ‖g • y‖ = ‖y‖) (n : ℕ) : ∀ (x : K) (O : Finset K), #O = n → (∀ v, v ∈ O ↔ ∃ g : Γ, g • x = v) → ∀ ε : ℝ, (∀ g : Γ, ‖g • x - x‖ ≤ ε) →
    ∃ y, (∀ g : Γ, g • y = y) ∧ ‖x - y‖ ≤ (p : ℝ) ^ (axExponent p n / 2) * ε := by
  induction n using Nat.strong_induction_on with | _ n ih
  rintro x O rfl hO ε h
  have e0 : 0 ≤ ε := by simpa using h 1
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have p0 : (0 : ℝ) < p := by linarith
  by_cases n1 : #O ≤ 1
  · exact ⟨x, fun g => card_le_one.1 n1 _ ((hO _).2 ⟨g, rfl⟩) _ ((hO _).2 ⟨1, one_smul _ _⟩), by simp; positivity⟩
  obtain ⟨q, q1, qn, hc⟩ := exists_norm_choose_eq_one_or_prime_pow (F := K) hp np (not_le.1 n1)
  obtain ⟨z, m, c, b⟩ := exists_hasseDeriv_root_near O x qn e0 fun v m => by obtain ⟨g, rfl⟩ := (hO v).1 m; exact h g
  have st : ∀ g : Γ, g • z ∈ (hasseDeriv q (∏ v ∈ O, (X - C v))).roots := fun g => by
    have e : O.image (g • ·) = O := eq_of_subset_of_card_le (image_subset_iff.2 fun v m => by obtain ⟨t, rfl⟩ := (hO v).1 m; exact (hO _).2 ⟨g * t, mul_smul ..⟩) (card_image_of_injective _ (MulAction.injective g)).ge
    have f : g • ∏ v ∈ O, (X - C v) = ∏ v ∈ O, (X - C v) := by
      conv_rhs => rw [← e, prod_image (MulAction.injective g).injOn]
      simp [smul_prod', smul_sub, smul_C]
    have f' : g • hasseDeriv q (∏ v ∈ O, (X - C v)) = hasseDeriv q (∏ v ∈ O, (X - C v)) := by
      conv_rhs => rw [← f]
      ext i
      rw [coeff_smul, hasseDeriv_coeff, hasseDeriv_coeff, coeff_smul, smul_mul', show g • ((i + q).choose q : K) = _ from map_natCast (MulSemiringAction.toRingHom Γ K g) _]
    rw [mem_roots'] at m ⊢
    exact ⟨m.1, by rw [IsRoot, ← f', smul_eval_smul, m.2, smul_zero]⟩
  let O' := (hasseDeriv q (∏ v ∈ O, (X - C v))).roots.toFinset.filter fun v => ∃ g : Γ, g • z = v
  have d : #O' ≤ #O - q := (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans c.le)
  obtain ⟨y, hy, k⟩ := ih _ (by omega) z O' rfl (fun v => ⟨fun m => (mem_filter.1 m).2, fun ⟨g, e⟩ => mem_filter.2 ⟨Multiset.mem_toFinset.2 (e ▸ st g), g, e⟩⟩) (max ‖x - z‖ ε) fun g => by
    rw [show g • z - z = g • x - x + (x - z) - g • (x - z) by rw [smul_sub]; ring]
    exact adm_sub_le (adm_add_le (le_max_of_le_right (h g)) (le_max_left _ _)) ((iso _ _).trans_le (le_max_left _ _))
  refine ⟨y, hy, le_trans (b := (p : ℝ) ^ (axExponent p #O' / 2) * max ‖x - z‖ ε) ?_ ?_⟩
  · rw [← sub_add_sub_cancel x z y]
    exact adm_add_le ((le_max_left _ _).trans (le_mul_of_one_le_left (le_max_of_le_right e0) (Real.one_le_rpow p1 (div_nonneg (axExponent_nonneg hp.one_lt _) zero_le_two)))) k
  have d0 : #O - q ≠ 0 := by omega
  rcases hc with hc | ⟨k, hn, hq, hc⟩
  · rw [hc, one_mul, pow_le_pow_iff_left₀ (norm_nonneg _) e0 d0] at b
    rw [max_eq_right b]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le p1 (div_le_div_of_nonneg_right (axExponent_mono hp.one_lt (by omega)) zero_le_two)) e0
  rw [hc, inv_mul_le_iff₀ p0, ← Real.rpow_inv_natCast_pow p0.le d0, ← mul_pow, pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) d0] at b
  refine (mul_le_mul_of_nonneg_left (max_le b (le_mul_of_one_le_left e0 (Real.one_le_rpow p1 (by positivity)))) (by positivity)).trans ?_
  rw [← mul_assoc, ← Real.rpow_add p0]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le p1 ?_) e0
  rw [hq, hn] at d ⊢
  exact sen_st p3 k _ d
end ProPGrothendieck.SO.G
