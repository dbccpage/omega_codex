import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_pos_lower_bound_finset {α : Type} (S : Finset α) (f : α → ℝ) (h : ∀ a ∈ S, 0 < f a) : ∃ R > (0 : ℝ), ∀ a ∈ S, R ≤ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨R, R0, hR⟩ := ih fun b m => h b (Finset.mem_insert_of_mem m)
    refine ⟨min R (f a), lt_min R0 (h a (Finset.mem_insert_self a S)), fun b m => ?_⟩
    rcases Finset.mem_insert.1 m with rfl | m
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hR b m)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
theorem iw_map_ringAut {w : AbsoluteValue F ℝ} {σ : RingAut F} (k : ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ _ c) (nw : NormalizedValueCondition p w) {y : F} (h : DiscValueCondition p (comapRingAut w σ) y) : DiscValueCondition p w (σ y) := by
  obtain ⟨a, r, -, b, r0, c⟩ := h
  exact ⟨a, r, nw, b, r0, fun e => by simpa only [comapRingAut_apply, map_sub, k] using c e⟩
theorem valuation_eq_one_of_near_unit {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) {a₀ a : F} {b : Qb p} (np : ‖(p : Qb p)‖ < 1) (u0 : V.valuation a₀ = 1) (b1 : ‖b‖ ≤ 1)
    (l : V.valuation ((p : Qb p)⁻¹ • ((a - a₀) / a₀) - algebraMap _ F b) < 1) : V.valuation a = 1 := by
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have a0 : a₀ ≠ 0 := fun o => by simp [o] at u0
  have c0 : 1 + (p : Qb p) * b ≠ 0 := fun o => by
    have e : (p : Qb p) * b = -1 := eq_neg_of_add_eq_zero_right o
    have := congrArg norm e
    rw [norm_mul, norm_neg, norm_one] at this
    exact absurd this (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) np b1).ne
  have q0 : algebraMap (Qb p) F p ≠ 0 := (map_ne_zero (algebraMap (Qb p) F)).2 p0
  have s : a / a₀ - algebraMap _ F (1 + (p : Qb p) * b) = algebraMap _ F (p : Qb p) * ((p : Qb p)⁻¹ • ((a - a₀) / a₀) - algebraMap _ F b) := by
    rw [Algebra.smul_def, map_inv₀, map_add, map_mul, map_one]
    field_simp
    ring
  have t : V.valuation (a / a₀) = 1 := by
    rw [← valuation_algebraMap_eq_one_of_ne_zero₅ pl c0]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rwa [s, map_mul, valuation_algebraMap_eq_one_of_ne_zero₅ pl p0, one_mul, valuation_algebraMap_eq_one_of_ne_zero₅ pl c0]
  rwa [map_div₀, u0, div_one] at t
end
section
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p)
theorem logDeriv_kummer_root_mem_fixedField {ζ : ℕ → Qb p} {O' : OpenSubgroup X.P} {e : O'.toSubgroup →* Multiplicative ℤ_[p]} {k : ℕ} {z : X.T.KK} (h : F.Km X.T ζ e k z) : (p : X.T.KK) ^ k * X.D z / z ∈ fx (Qb p) X.T.af O' :=
  (mem_fixedField_action_iff X _ _).2 fun d m => by
    have a : X.T.af d z = _ := h.2 ⟨d, m⟩
    have c0 : algebraMap (Qb p) X.T.KK (ζ k ^ (e ⟨d, m⟩).toAdd.appr k) ≠ 0 := fun o => by
      rw [Algebra.smul_def, o, zero_mul] at a
      exact h.1 ((map_eq_zero_iff _ (X.T.af d).injective).1 a)
    rw [map_div₀, map_mul, map_pow, map_natCast, ← derivation_action_comm₂, a, Derivation.map_smul, Algebra.smul_def, Algebra.smul_def, mul_left_comm, mul_div_mul_left _ _ c0]
theorem exists_finset_coset_representatives (O O₁ : OpenSubgroup X.P) : ∃ S : Finset X.P, ∀ d ∈ O, ∃ d₀ ∈ S, d₀⁻¹ * d ∈ O₁ := by
  classical
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have := (O₁.toSubgroup.subgroupOf O.toSubgroup).quotient_finite_of_isOpen (O₁.isOpen'.preimage continuous_subtype_val)
  have := Fintype.ofFinite (O.toSubgroup ⧸ O₁.toSubgroup.subgroupOf O.toSubgroup)
  refine ⟨Finset.univ.image fun q : O.toSubgroup ⧸ O₁.toSubgroup.subgroupOf O.toSubgroup => q.out.1, fun d hd => ?_⟩
  have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (⟨d, hd⟩ : O.toSubgroup) : O.toSubgroup ⧸ O₁.toSubgroup.subgroupOf O.toSubgroup))
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨d, hd⟩)), Subgroup.mem_subgroupOf.1 h⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
