import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.Degree

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open KaehlerDifferential Module Filter Topology
open scoped Matrix.Module NNReal

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra K L]

theorem exists_cover_ball (p : ℕ) [Fact p.Prime] (G : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ r ≥ 1,
    ∃ S : Finset (Fin G → ℚ_[p]), S.card ≤ C * r ^ G ∧ ∀ a, ‖a‖ ≤ r → ∃ s ∈ S, ‖a - s‖ < ε := by
  classical
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (p : ℚ_[p]) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨(p ^ (m + 1)) ^ G, fun r hr => ?_⟩
  obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near hr hp
  refine ⟨.image (fun (b : Fin G → Fin (p ^ (m + (n + 1)))) i => (b i : ℕ) / p ^ (n + 1)) .univ, ?_, fun a ha => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, ← mul_pow, add_comm n, ← add_assoc, pow_add p]
    push_cast
    gcongr
  have e : ‖(p : ℚ_[p]) ^ (n + 1)‖ = ((p : ℝ) ^ (n + 1))⁻¹ := by rw [norm_pow, Padic.norm_p, inv_pow]
  let x i : ℤ_[p] := ⟨a i * p ^ (n + 1), by
    rw [norm_mul, e]
    exact div_le_one_of_le₀ ((norm_le_pi_norm a i).trans (ha.trans h₂.le)) (by positivity)⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun i => ⟨_, (x i).appr_lt _⟩),
    (pi_norm_lt_iff hε).2 fun i => lt_of_le_of_lt ?_ hm⟩
  rw [Pi.sub_apply, sub_div' (pow_ne_zero _ p0), norm_div, e, div_le_iff₀ (by positivity)]
  refine le_of_le_of_eq ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 ((x i).appr_spec (m + (n + 1)))) ?_
  simp only [zpow_neg, zpow_natCast]
  ring

theorem finrank_adjoin_radicals_le {B : Set L} (one : 1 ∈ B)
    (mul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ Submodule.span K B) {S : Finset L} (hS : B ⊆ S) :
    FiniteDimensional K (IntermediateField.adjoin K B) ∧ finrank K (IntermediateField.adjoin K B) ≤ S.card := by
  let A := (Submodule.span K B).toSubalgebra (Submodule.subset_span one) fun a b ha hb =>
    (Submodule.span_mul_span K B B).trans_le (Submodule.span_le.2 (Set.mul_subset_iff.2 mul))
      (Submodule.mul_mem_mul ha hb)
  have le : (IntermediateField.adjoin K B).toSubalgebra.toSubmodule ≤ Submodule.span K S := by
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun a ha => (IsIntegral.of_mem_of_fg A
      (Submodule.fg_span (S.finite_toSet.subset hS)) a (Submodule.subset_span ha)).isAlgebraic]
    exact fun a ha => Submodule.span_mono hS (Algebra.adjoin_le (S := A) Submodule.subset_span ha)
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans (finrank_span_finset_le_card S)⟩

theorem exists_bound_pow {P : Type} [Field P] [CharZero P] {δ : P} {s : ℚ} (hs : |s| < 2)
    (hδ : δ ^ 2 - s * δ + 1 = 0) : ∃ R : ℚ, ∀ j : ℕ, ∃ a b : ℚ, δ ^ j = a + b * δ ∧ |a| ≤ R ∧ |b| ≤ R := by
  refine ⟨4 / (4 - s ^ 2) + 1, fun j => ?_⟩
  obtain ⟨a, b, e, h⟩ : ∃ a b : ℚ, δ ^ j = a + b * δ ∧ a ^ 2 + s * a * b + b ^ 2 = 1 := by
    induction j with
    | zero => exact ⟨1, 0, by simp⟩
    | succ j ih =>
      obtain ⟨a, b, e, h⟩ := ih
      exact ⟨-b, a + s * b, by push_cast; linear_combination δ * e + b * hδ, by linear_combination h⟩
  have key (a b : ℚ) (h : a ^ 2 + s * a * b + b ^ 2 = 1) : |a| ≤ 4 / (4 - s ^ 2) + 1 := by
    have : a ^ 2 ≤ 4 / (4 - s ^ 2) :=
      (le_div_iff₀ (by nlinarith [abs_lt.1 hs])).2 (by nlinarith [sq_nonneg (s * a + 2 * b)])
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (a + 1)], by nlinarith [sq_nonneg (a - 1)]⟩
  exact ⟨a, b, e, key a b h, key b a (by linear_combination h)⟩

theorem IsFirstKind.le_of_finrank_le [Algebra k K] [Algebra k L] [IsScalarTower k K L] [Algebra k ℂ]
    [CharZero k] [Countable k] [Algebra.EssFiniteType k K] {t G q : ℕ} {ω : Basis (Fin t) K Ω[K⁄k]}
    (hω : IsFirstKind ω) {P : Type} [Field P] [CharZero P] {δ : P} {s : ℚ} (hs : |s| < 2)
    (hδ : δ ^ 2 - s * δ + 1 = 0) (hq : 1 < q) (W : P →+ Fin t → Ω[L⁄k]) {N : Matrix (Fin t) (Fin t) k}
    (h1 : W 1 = mapForm (IsScalarTower.toAlgHom k K L) ∘ ω) (hN : W δ = N • W 1) {C : ℝ}
    (h : ∀ j : ℕ, ∃ (E : IntermediateField K L) (φ : K →ₐ[k] L), FiniteDimensional K E ∧
      finrank K E ≤ C * (q ^ (2 * j)) ^ G ∧ (∀ f, φ f ∈ E) ∧ W ((δ / q) ^ j) = mapForm φ ∘ ω) : t ≤ G := by
  choose E φ fin hE hφ hW using h
  obtain ⟨R, hR⟩ := exists_bound_pow hs hδ
  choose a b e ha hb using hR
  obtain ⟨B, hB⟩ : ∃ B, ∀ j, ‖algebraMap k ℂ ((a j : k) • 1 + (b j : k) • N).det‖₊ < B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ × ℂ) R).bddAbove_image
      (f := fun z => ‖(z.1 • 1 + z.2 • N.map (algebraMap k ℂ)).det‖₊) (Continuous.continuousOn (by fun_prop))
    refine ⟨B + 1, fun j => (hB ⟨(a j, b j), ?_, ?_⟩).trans_lt (lt_add_one B)⟩
    · rw [mem_closedBall_zero_iff, norm_prod_le_iff, Complex.norm_ratCast, Complex.norm_ratCast]
      exact ⟨mod_cast ha j, mod_cast hb j⟩
    · rw [RingHom.map_det, map_add, map_ratCast_smul _ k ℂ, map_ratCast_smul _ k ℂ, map_one]
      rfl
  obtain ⟨c, c0, hc⟩ := hω.exists_le_finrank_mul (fun j => E j)
    (fun j => ⟨(φ j).toRingHom.codRestrict (E j) (hφ j), fun c => Subtype.ext ((φ j).commutes c)⟩)
    (fun j => ((q ^ j : ℚ)⁻¹ : ℚ).cast (K := k) • ((a j : k) • 1 + (b j : k) • N)) (fun j => (q ^ j : ℝ≥0)⁻¹ ^ t * B)
    (fun j => by
      have : (δ / q) ^ j = ((q ^ j : ℚ)⁻¹ : ℚ).cast (K := P) • ((a j : P) • 1 + (b j : P) • δ) := by
        rw [div_pow, e]; simp [div_eq_inv_mul]
      have w := hW j
      rw [this, map_ratCast_smul W P k, map_add, map_ratCast_smul W P k, map_ratCast_smul W P k, hN,
        ← smul_one_smul (Matrix (Fin t) (Fin t) k) (a j : k), ← smul_assoc (b j : k), ← add_smul,
        ← smul_assoc, h1] at w
      refine funext fun i => mapForm_injective ((E j).val.restrictScalars k) ?_
      simp only [Matrix.Module.smul_apply, Function.comp, map_sum, map_smul, mapForm_mapForm]
      exact (congrFun w i).symm)
    fun j => by
      rw [Matrix.det_smul, map_mul, nnnorm_mul]
      convert mul_lt_mul_of_pos_left (hB j) (by positivity : 0 < (q ^ j : ℝ≥0)⁻¹ ^ t)
      simp
  by_contra! ht
  have q1 : (1 : ℝ) < q := mod_cast hq
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (q : ℝ) ^ (2 * G) / q ^ (2 * t)) (by positivity)
    ((div_lt_one (by positivity)).2 (pow_lt_pow_right₀ q1 (by omega)))).const_mul (C * B ^ 2)
  rw [mul_zero] at lim
  refine (NNReal.coe_pos.2 c0).not_ge (ge_of_tendsto' lim fun j => (NNReal.coe_le_coe.2 (hc j)).trans ?_)
  push_cast
  exact (mul_le_mul_of_nonneg_right (hE j) (sq_nonneg _)).trans_eq (by ring)

theorem one_le_norm_mul_den {p : ℕ} [Fact p.Prime] {δ : ℚ_[p]} {s : ℚ} (h : ‖δ‖ < 1)
    (hδ : δ ^ 2 - s * δ + 1 = 0) : 1 ≤ ‖δ‖ * s.den := by
  have h1 : 1 ≤ ‖s * δ‖ := by
    have := IsUltrametricDist.norm_add_le_max (s * δ) (-δ ^ 2)
    rw [show s * δ + -δ ^ 2 = 1 by linear_combination -hδ, norm_one, norm_neg, norm_pow] at this
    exact (le_max_iff.1 this).resolve_right (pow_lt_one₀ (norm_nonneg _) h two_ne_zero).not_ge
  have h2 : ‖(s.den : ℚ_[p])‖⁻¹ ≤ s.den := by
    rw [Padic.norm_eq_zpow_neg_valuation (by simp), zpow_neg, inv_inv, Padic.valuation_natCast, zpow_natCast]
    exact_mod_cast Nat.le_of_dvd s.den_pos pow_padicValNat_dvd
  rw [mul_comm, norm_mul, Rat.cast_def, norm_div] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)).trans h2) (norm_nonneg _))

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume
