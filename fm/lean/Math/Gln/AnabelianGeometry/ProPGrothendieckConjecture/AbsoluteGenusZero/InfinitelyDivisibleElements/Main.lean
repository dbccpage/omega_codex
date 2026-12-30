import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open PadicInt IntermediateField
theorem sa_div {L : Type} [Field L] [NumberField L] {p : ℕ} (hp : 1 < p) {a : L} (a0 : a ≠ 0) (h : ∀ n, ∃ w, w ^ p ^ n = a) : IsOfFinOrder a := by
  choose w e using h
  obtain ⟨n, m, l, q⟩ := (NumberField.finite_setOfPred_mulHeight₁_le L (Height.mulHeight₁ a)).exists_lt_map_eq_of_forall_mem (f := w) fun n => by
    show Height.mulHeight₁ (w n) ≤ _
    rw [← e n, Height.mulHeight₁_pow]
    exact le_self_pow₀ (Height.one_le_mulHeight₁ _) (by positivity)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  have t := e (n + k + 1)
  rw [← q, add_assoc, pow_add, pow_mul, e n] at t
  obtain ⟨j, y⟩ := Nat.exists_eq_add_of_lt (Nat.one_lt_pow (n := k + 1) (by omega) hp)
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨1 + j, by omega, mul_right_cancel₀ a0 ?_⟩
  rw [← pow_succ, ← y, t, one_mul]
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
theorem sa_fix (T : Subgroup (Ω ≃ₐ[K] Ω)) {σ} (m : σ ∈ T) {j : ℕ} {r : Ω} (r0 : r ≠ 0) (a : ∀ τ ∈ T, τ (r ^ p ^ j) = r ^ p ^ j)
    (b : ∀ τ ∈ T, MeasureValuedCocycles.cy p K Ω τ = 1 → τ r = r) {c : ℕ} (e : c = (toZModPow j (MeasureValuedCocycles.cy p K Ω σ).1).val) : ∀ τ ∈ T, τ (σ r / r ^ c) = σ r / r ^ c := fun τ n => by
  have z : (τ r / r) ^ p ^ j = 1 := by rw [div_pow, ← map_pow, a τ n, div_self (pow_ne_zero _ r0)]
  have s : σ (τ r / r) = (τ r / r) ^ c := e ▸ cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ σ) _ z
  have u := congrArg (σ * τ :) (b ((σ * τ)⁻¹ * (τ * σ)) (mul_mem (inv_mem (mul_mem m n)) (mul_mem n m)) (by
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (MeasureValuedCocycles.cy p K Ω σ), inv_mul_cancel]))
  rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at u
  have t0 : τ r ≠ 0 := by simpa using r0
  have s0 : σ r ≠ 0 := by simpa using r0
  rw [map_div₀, div_eq_iff s0] at s
  rw [map_div₀, map_pow, u, s, div_pow]
  field_simp
omit [CharZero Ω] [IsAlgClosed Ω] in
theorem exists_bezout_one_sub_toZModPow {v : ℤ_[p]} (h : v ≠ 1) : ∃ m : ℕ, ∀ n, ∃ d k : ℤ, (1 - ((toZModPow n v).val : ℤ)) * d + k * (p ^ n : ℕ) = (p ^ m : ℕ) := by
  have h0 : 1 - v ≠ 0 := sub_ne_zero.2 h.symm
  refine ⟨(1 - v).valuation, fun n => ?_⟩
  have s := unitCoeff_spec h0
  generalize unitCoeff h0 = u at s
  generalize (1 - v).valuation = m at s
  replace s : (1 - v) * (u⁻¹).1 = p ^ m := by rw [s, mul_right_comm, Units.mul_inv, one_mul]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p ^ m : ℕ) - (1 - ((toZModPow n v).val : ℤ)) * ((toZModPow n (u⁻¹).1).val : ℤ)) (p ^ n)).1 (by
    have := congrArg (toZModPow n) s
    rw [map_mul, map_sub, map_one, map_pow, map_natCast] at this
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, this, sub_self])
  exact ⟨_, k, by rw [mul_comm k, ← e, add_sub_cancel]⟩
theorem sa_holds : RootsInFiniteCyclotomicExtension := fun p _ K Ω _ _ _ _ _ U x y x0 h => by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨E, fE, sE⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 U.mem_nhds_one
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  let L := E ⊔ K⟮x⟯
  have : NumberField L := .of_module_finite K L
  have xL : x ∈ L := (le_sup_right : K⟮x⟯ ≤ L) (mem_adjoin_simple_self K x)
  have b : ∀ n, ∀ τ ∈ L.fixingSubgroup, MeasureValuedCocycles.cy p K Ω τ = 1 → τ (y n) = y n := fun n τ t => (h n).2 τ (sE (fixingSubgroup_antitone le_sup_left t))
  have f : ∀ z, (∀ τ ∈ L.fixingSubgroup, τ z = z) → z ∈ L := fun z t => (InfiniteGalois.fixedField_fixingSubgroup L).le fun τ => t τ.1 τ.2
  have g : ∀ m : ℕ, (∀ n, ∃ w ∈ L, w ^ p ^ n = x ^ p ^ m) → IsOfFinOrder x := fun m t =>
    ((algebraMap L Ω).toMonoidHom.isOfFinOrder (sa_div hp (a := (⟨x, xL⟩ : L) ^ p ^ m) (pow_ne_zero _ fun e => x0 (congrArg Subtype.val e))
      fun n => let ⟨w, i, e⟩ := t n; ⟨⟨w, i⟩, Subtype.ext e⟩)).of_pow (by positivity)
  by_cases c : ∀ σ ∈ L.fixingSubgroup, MeasureValuedCocycles.cy p K Ω σ = 1
  · exact g 0 fun n => ⟨y n, f _ fun τ t => b n τ t (c τ t), by simp [(h n).1]⟩
  push Not at c
  obtain ⟨σ, s, c⟩ := c
  obtain ⟨m, e⟩ := exists_bezout_one_sub_toZModPow (v := (MeasureValuedCocycles.cy p K Ω σ).1) (by simpa using c)
  refine g m fun n => ?_
  obtain ⟨d, k, e⟩ := e n
  have y0 : y n ≠ 0 := fun z => x0 (by rw [← (h n).1, z, zero_pow (by positivity)])
  have a : ∀ τ ∈ L.fixingSubgroup, τ (y n ^ p ^ n) = y n ^ p ^ n := fun τ t => by rw [(h n).1]; exact t ⟨x, xL⟩
  refine ⟨_, mul_mem (zpow_mem (f _ (sa_fix _ s y0 a (b n) rfl)) d) (zpow_mem xL k), ?_⟩
  rw [mul_pow, ← zpow_natCast (_ ^ d), zpow_comm, zpow_natCast, div_pow, ← map_pow, a σ s, pow_right_comm, (h n).1, ← zpow_natCast x (p ^ m), ← e,
    zpow_add₀ x0, zpow_mul, zpow_mul, zpow_sub₀ x0, zpow_one, zpow_natCast, zpow_natCast]
theorem sa_member : ∃ (U : OpenSubgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (x : AlgebraicClosure ℚ) (y : ℕ → AlgebraicClosure ℚ), x ≠ 0 ∧ x ≠ 1 ∧
    ∀ n, y n ^ 3 ^ n = x ∧ ∀ g ∈ U, MeasureValuedCocycles.cy 3 ℚ _ g = 1 → g (y n) = y n :=
  ⟨⊤, -1, fun _ => -1, by norm_num, by norm_num, fun n => ⟨Odd.neg_one_pow (Odd.pow (by decide)), fun _ _ _ => by simp⟩⟩
end ProPGrothendieck.AbsoluteGenusZero
