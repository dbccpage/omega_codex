import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
open Polynomial DefiniteUnitaryGroup
namespace BaseChangeAndInduction.T
section
variable {F κ : Type} [Field F] [Field κ] [Algebra F κ] [Fintype F] [Fintype κ]

theorem pow_of_fixed (τ : κ ≃ₐ[F] κ) (e : ℕ) (h1 : e ∣ orderOf τ) (h2 : e ∣ Fintype.card F - 1)
    (x : κ) (hx : τ x = x) : ∃ y, y ^ e = x := by
  let L := IntermediateField.fixedField (Subgroup.zpowers τ)
  have hx' : x ∈ L := by
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer _ x)).2 hx hf
  obtain ⟨y, hy⟩ := FiniteField.norm_surjective L κ ⟨x, hx'⟩
  have h3 := FiniteField.algebraMap_norm_eq_pow_sum L κ y
  rw [hy, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers] at h3
  have h4 : (Nat.card L : ZMod e) = 1 := by
    have := Fintype.ofFinite L
    have h5 : (Fintype.card F : ZMod e) = 1 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 h2
      rwa [Nat.cast_sub Fintype.card_pos, sub_eq_zero, Nat.cast_one] at this
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), Nat.cast_pow, h5, one_pow]
  obtain ⟨m, hm⟩ : e ∣ ∑ i ∈ Finset.range (orderOf τ), Nat.card L ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [h4] using (ZMod.natCast_eq_zero_iff _ _).2 h1
  exact ⟨y ^ m, by rw [← pow_mul, mul_comm, ← hm]; exact h3.symm⟩

theorem order_of_fix (σ : κ ≃ₐ[F] κ) (h : ∀ x, σ x = x → x ∈ (algebraMap F κ).range) :
    orderOf σ = Module.finrank F κ := by
  have : IntermediateField.fixedField (Subgroup.zpowers σ) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    exact IntermediateField.mem_bot.2 (h x (hx σ (Subgroup.mem_zpowers σ)))
  rw [← Nat.card_zpowers, ← IntermediateField.finrank_fixedField_eq_card, this,
    IntermediateField.finrank_bot']

omit [Fintype F] [Fintype κ] in
theorem add_split (σ : κ ≃ₐ[F] κ) (h : ∀ x, σ x = x → x ∈ (algebraMap F κ).range) (c : ℕ)
    (hc : (c : F) ≠ 0) (h1 : σ ^ c = 1) (x : κ) : ∃ a y, x = algebraMap F κ a + (σ y - y) := by
  have k1 : ∀ i : ℕ, ∃ y, (σ ^ i) x = x + (σ y - y) := fun i => by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      exact ⟨y + (σ ^ i) x, by rw [pow_succ', AlgEquiv.mul_apply, map_add]; linear_combination hy⟩
  choose y hy using k1
  obtain ⟨a, ha⟩ := h (∑ i ∈ Finset.range c, (σ ^ i) x) (by
    rw [← sub_eq_zero, map_sum, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun i => (σ ^ i) x) c
    simp only [pow_succ', AlgEquiv.mul_apply] at this
    rw [this, h1]; simp)
  refine ⟨a / c, -(algebraMap F κ c)⁻¹ * ∑ i ∈ Finset.range c, y i, ?_⟩
  have hc' : algebraMap F κ c ≠ 0 := (_root_.map_ne_zero _).2 hc
  simp only [hy, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at ha
  rw [map_div₀, ha, map_mul, map_neg, map_inv₀, AlgEquiv.commutes, map_sum, ← map_natCast (algebraMap F κ)]
  field_simp
  ring
end

variable {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [NormedDivisionRing D] [IsUltrametricDist D] [NormedAlgebra k D] [FiniteDimensional k D]
  {F κ : Type} [Field F] [Field κ] [Algebra F κ] [Fintype F] [Fintype κ] (r : Res k F) (ρ : Res D κ)
  (hρ : ∀ a, ρ.red (inc D a) = algebraMap F κ (r.red a))
set_option linter.unusedSectionVars false

include hρ in
theorem leib (θ : closedUnitBallSubring₉ D) (y : D) (z : Dˣ) (hT : ρ.red (cjD z θ) = ρ.red θ)
    (hz : θ * y - y * θ = z) (p : (closedUnitBallSubring₉ k)[X]) : ∃ u : closedUnitBallSubring₉ D,
    evalUnitBallPolynomial p θ * y - y * evalUnitBallPolynomial p θ = u * z ∧ ρ.red u = aeval (ρ.red θ) (p.map r.red).derivative := by
  have hp : ∀ i : ℕ, ∃ u : closedUnitBallSubring₉ D, (θ : D) ^ i * y - y * θ ^ i = u * z ∧
      ρ.red u = i * ρ.red θ ^ (i - 1) := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨u, h1, h2⟩ := ih
      refine ⟨θ * u + cjD z (θ ^ i), ?_, ?_⟩
      · rw [Subring.coe_add, coe_unitBallConj, add_mul, Units.inv_mul_cancel_right, Subring.coe_mul,
          mul_assoc _ _ (z : D), ← h1, ← hz, Subring.coe_pow, pow_succ']
        noncomm_ring
      · rw [map_add, map_pow, map_pow, hT, map_mul, h2]
        rcases i with _ | i
        · simp
        · simp only [Nat.add_sub_cancel]; push_cast; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, hp, hp'⟩ := hp; obtain ⟨d, hq, hq'⟩ := hq
    refine ⟨c + d, ?_, by simp [hp', hq']⟩
    rw [unitBallEval_add, Subring.coe_add, Subring.coe_add, add_mul c.1, ← hp, ← hq]
    noncomm_ring
  | monomial i a =>
    obtain ⟨u, h1, h2⟩ := hp i
    refine ⟨inc D a * u, ?_, ?_⟩
    · rw [unitBallEval_monomial, Subring.coe_mul, Subring.coe_mul, mul_assoc _ _ (z : D), ← h1, Subring.coe_pow,
        inc_coe, ← mul_assoc y, ← Algebra.commutes]
      noncomm_ring
    · rw [map_mul, h2, hρ, Polynomial.map_monomial, derivative_monomial, aeval_monomial]
      simp [mul_assoc]

include hρ in
theorem fixed_mem (hc : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a) (x : κ)
    (hx : ∀ z t, ρ.red t = x → ρ.red (cjD z t) = x) : x ∈ (algebraMap F κ).range := by
  obtain ⟨p, h5, -⟩ := lifts_and_natDegree_eq_and_monic (f := r.red) (p := minpoly F x)
    ((lifts_iff_coeff_lifts _).2 fun i => r.surj _) (minpoly.monic (Algebra.IsIntegral.isIntegral _))
  have hs := (Algebra.IsSeparable.isSeparable F x).aeval_derivative_ne_zero (minpoly.aeval F x)
  obtain ⟨θ, hθ, h4⟩ := hensel r ρ hρ p x (by rw [h5, minpoly.aeval]) (by rwa [h5])
  obtain ⟨a, ha⟩ := hc θ fun y => by
    by_contra hy
    obtain ⟨u, h6, h7⟩ := leib r ρ hρ θ y (Units.mk0 _ (sub_ne_zero.2 hy)) ((hx _ _ hθ).trans hθ.symm) rfl p
    rw [h4, eq_comm] at h6
    have : u = 0 := by simpa [sub_ne_zero.2 hy] using h6
    rw [this, map_zero, h5, hθ] at h7
    exact hs h7.symm
  have hc1 : ‖a‖ ≤ 1 := by rw [← norm_algebraMap' D, ← ha]; exact norm_coe_closedUnitBallSubring_le_one θ
  have e : θ = inc D ⟨a, hc1⟩ := Subtype.ext ha
  exact ⟨_, by rw [← hρ, ← e, hθ]⟩

theorem unitBallConj_mul (z z' : Dˣ) (t) : cjD (z * z') t = cjD z (cjD z' t) :=
  Subtype.ext (by simp [coe_unitBallConj, mul_assoc])

theorem unitBallConj_one (t : closedUnitBallSubring₉ D) : cjD 1 t = t := Subtype.ext (by simp [coe_unitBallConj])

theorem residue_unitBallConj_of_norm_one (u : Dˣ) (h2 : ‖(u : D)‖ = 1) (t) : ρ.red (cjD u t) = ρ.red t := by
  let u' : closedUnitBallSubring₉ D := ⟨u, h2.le⟩
  have h3 : cjD u t * u' = u' * t := Subtype.ext (by simp [coe_unitBallConj, u'])
  have h4 := congrArg ρ.red h3
  rw [map_mul, map_mul, mul_comm] at h4
  exact mul_left_cancel₀ (ρ.ne.2 h2) h4

include hρ in
theorem exists_sig : ∃ s : Dˣ →* (κ ≃ₐ[F] κ), ∀ z t, s z (ρ.red t) = ρ.red (cjD z t) := by
  have k1 : ∀ P : Dˣ, ∃ σ : κ ≃ₐ[F] κ, ∀ t, σ (ρ.red t) = ρ.red (cjD P t) := fun P => by
    let σ₀ : κ →+* κ := ρ.red.liftOfSurjective ρ.surj ⟨ρ.red.comp (cjD P), fun a ha => by
      rw [RingHom.mem_ker] at *
      rw [RingHom.comp_apply, ρ.ker, norm_unitBallConj]
      exact (ρ.ker a).1 ha⟩
    have hσ : ∀ t, σ₀ (ρ.red t) = ρ.red (cjD P t) := fun t => by
      simp only [σ₀]
      rw [RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]; rfl
    let σ : κ →ₐ[F] κ := { σ₀ with
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := r.surj a
        rw [← hρ]
        refine (hσ _).trans (congrArg _ (Subtype.ext ?_))
        rw [coe_unitBallConj, inc_coe, ← Algebra.commutes, Units.mul_inv_cancel_right] }
    exact ⟨AlgEquiv.ofBijective σ σ.bijective, hσ⟩
  choose s hs using k1
  refine ⟨MonoidHom.mk' s fun a b => AlgEquiv.ext fun x => ?_, hs⟩
  obtain ⟨t, rfl⟩ := ρ.surj x
  rw [AlgEquiv.mul_apply, hs, hs, hs, unitBallConj_mul]

theorem unit_part (P : Dˣ) (z : Dˣ) (m : ℤ) (h : ‖(z : D)‖ = ‖(P : D)‖ ^ m) :
    ‖((z * P ^ (-m) : Dˣ) : D)‖ = 1 := by
  rw [Units.val_mul, norm_mul, h, Units.val_zpow_eq_zpow_val, norm_zpow,
    ← zpow_add₀ (norm_ne_zero_iff.2 P.ne_zero)]
  simp

include hρ in
theorem fixed_sig (hc : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a)
    (s : Dˣ →* (κ ≃ₐ[F] κ)) (hs : ∀ z t, s z (ρ.red t) = ρ.red (cjD z t)) (P : Dˣ)
    (hP : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖(P : D)‖ ^ m) (x : κ) (hx : s P x = x) :
    x ∈ (algebraMap F κ).range := by
  refine fixed_mem r ρ hρ hc x fun z t ht => ?_
  obtain ⟨m, h⟩ := hP z z.ne_zero
  have h1 : s (P ^ m) x = x := by
    rw [map_zpow]
    exact (MulAction.stabilizer (κ ≃ₐ[F] κ) x).zpow_mem hx m
  have e : z = z * P ^ (-m) * P ^ m := by group
  rw [e, unitBallConj_mul, residue_unitBallConj_of_norm_one ρ _ (unit_part P z m h), ← hs, ht, h1]

end BaseChangeAndInduction.T
