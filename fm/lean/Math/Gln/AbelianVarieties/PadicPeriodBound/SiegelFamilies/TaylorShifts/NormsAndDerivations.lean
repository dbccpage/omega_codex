import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.TaylorSums

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.N
section
variable {R : Type} [NormedCommRing R] {x y : R} {ρ ε : ℝ}
theorem nmul (a : ‖x‖ ≤ ρ) (b : ‖y‖ ≤ ε) : ‖x * y‖ ≤ ρ * ε :=
  (norm_mul_le _ _).trans (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a))
theorem nml (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ ε) : ‖x * y‖ ≤ ε := (nmul a b).trans_eq (one_mul _)
theorem norm_mul_le_of_le_one_right (a : ‖x‖ ≤ ε) (b : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ε := (nmul a b).trans_eq (mul_one _)
variable [IsUltrametricDist R]
theorem nonarchimedean_norm_add_le₂ (a : ‖x‖ ≤ ρ) (b : ‖y‖ ≤ ρ) : ‖x + y‖ ≤ ρ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem nonarchimedean_norm_sub_le (a : ‖x‖ ≤ ρ) (b : ‖y‖ ≤ ρ) : ‖x - y‖ ≤ ρ := by rw [sub_eq_add_neg]; exact nonarchimedean_norm_add_le₂ a (by rwa [norm_neg])
def bl (R : Type) [NormedCommRing R] [IsUltrametricDist R] (h : 0 ≤ ρ) : AddSubgroup R :=
  AddSubgroup.ofSub {x | ‖x‖ ≤ ρ} ⟨0, by simpa⟩ fun _ hx _ hy => nonarchimedean_norm_add_le₂ hx (by rwa [norm_neg])
theorem isClosed_normBall (h : 0 ≤ ρ) : IsClosed (bl R h : Set R) := isClosed_le continuous_norm continuous_const
theorem nonarchimedean_norm_sum_le₂ {ι : Type} {s : Finset ι} {f : ι → R} (h0 : 0 ≤ ρ) (h : ∀ i ∈ s, ‖f i‖ ≤ ρ) : ‖∑ i ∈ s, f i‖ ≤ ρ := (bl R h0).sum_mem h
theorem norm_le_of_hasSum_of_forall_norm_le₂ {ι : Type} {f : ι → R} (hf : HasSum f y) (h0 : 0 ≤ ρ) (h : ∀ i, ‖f i‖ ≤ ρ) : ‖y‖ ≤ ρ :=
  hf.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg h0 h
def ub (h : ‖(1 : R)‖ = 1) : Subring R := { bl R zero_le_one with one_mem' := h.le, mul_mem' := nml }
end
theorem hs_mem {R ι σ : Type} [NormedCommRing R] [SetLike σ R] [AddSubmonoidClass σ R] {S : σ} (hS : IsClosed (S : Set R)) {f : ι → R} {y}
    (hf : HasSum f y) (h : ∀ i, f i ∈ S) : y ∈ S :=
  hS.mem_of_tendsto hf (.of_forall fun s => sum_mem fun i _ => h i)

section
variable {A A' : Type} [NormedCommRing A] [NormedCommRing A']
theorem cont {σ : Type} [FunLike σ A A'] [AddMonoidHomClass σ A A'] {f : σ} (h : ∀ x, ‖f x‖ ≤ ‖x‖) : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 (by simpa using h)
def IsTwistedDerivation (F F' : A →+* A') (η : A →+ A') : Prop := Continuous η ∧ ∀ x y, η (x * y) = F x * η y + F' y * η x
variable {F F' : A →+* A'} {η : A →+ A'}
theorem IsTwistedDerivation.one (h : IsTwistedDerivation F F' η) : η 1 = 0 := by simpa using h.2 1 1
theorem IsTwistedDerivation.inv (h : IsTwistedDerivation F F' η) {v w} (e : v * w = 1) (hw : η w = 0) : η v = 0 := by
  have := h.2 v w
  rw [e, h.one, hw, mul_zero, zero_add] at this
  rw [← one_mul (η v), ← map_one F', ← e, map_mul, mul_assoc, ← this, mul_zero]
theorem IsTwistedDerivation.cl (h : IsTwistedDerivation F F' η) (J : AddSubgroup A') (hJ : IsClosed (J : Set A')) {T : Set A} {S : Subring A} (e : S = (Subring.closure T).topologicalClosure)
    (hm : ∀ x ∈ S, ∀ y ∈ J, F x * y ∈ J ∧ F' x * y ∈ J) (hT : ∀ x ∈ T, η x ∈ J) {x} (hx : x ∈ S) : η x ∈ J := by
  subst e
  refine closure_minimal (t := η ⁻¹' J) (fun x hx => ?_) (hJ.preimage h.1) hx
  change η x ∈ J
  induction hx using Subring.closure_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | one => simp [h.one]
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | neg _ _ a => rw [map_neg]; exact neg_mem a
  | mul x y hx hy a b =>
    rw [h.2]
    exact add_mem (hm x (Subring.le_topologicalClosure _ hx) _ b).1 (hm y (Subring.le_topologicalClosure _ hy) _ a).2
theorem IsTwistedDerivation.cl0 (h : IsTwistedDerivation F F' η) {T : Set A} {S : Subring A} (e : S = (Subring.closure T).topologicalClosure)
    (hT : ∀ x ∈ T, η x = 0) {x} (hx : x ∈ S) : η x = 0 :=
  h.cl ⊥ isClosed_singleton e (by rintro _ _ _ rfl; simp) hT hx
theorem tw_der (D : Derivation ℤ A A) (h : ∀ x, ‖D x‖ ≤ ‖x‖) : IsTwistedDerivation (.id A) (.id A) (D : A →+ A) := ⟨cont h, D.leibniz⟩
theorem tw_sub (h : ∀ x, ‖F x‖ ≤ ‖x‖) (h' : ∀ x, ‖F' x‖ ≤ ‖x‖) : IsTwistedDerivation F F' ((F' : A →+ A') - F) :=
  ⟨(cont h').sub (cont h), fun x y => by simp; ring⟩
end

variable {q n n' g r : ℕ} [Fact q.Prime]
abbrev qi (q : ℕ) : ℝ := (q : ℝ)⁻¹
theorem q1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
theorem qi0 : 0 < qi q := inv_pos.2 (one_pos.trans q1)
theorem qi1 : qi q < 1 := inv_lt_one_of_one_lt₀ q1
theorem qp0 (m : ℕ) : 0 ≤ qi q ^ m := pow_nonneg qi0.le m
theorem qp1 (m : ℕ) : qi q ^ m ≤ 1 := pow_le_one₀ qi0.le qi1.le
theorem inv_natCast_pow_le_pow {m k : ℕ} (h : m ≤ k) : qi q ^ k ≤ qi q ^ m := pow_le_pow_of_le_one qi0.le qi1.le h
theorem norm_inv_factorial_mul_pow_le (h : q ≠ 2) (a : Fin r → ℕ) : ‖((∏ s, (a s).factorial : ℕ) : ℚ_[q])⁻¹‖ * qi q ^ ((∑ s, a s - 1) / 2) ≤ 1 := by
  obtain ⟨c, hc⟩ := Nat.prod_factorial_dvd_factorial_sum Finset.univ a
  generalize ∑ s, a s = k at hc
  have h2 := (Fact.out : q.Prime).two_le
  have h3 : padicValNat q k.factorial ≤ (k - 1) / 2 := by
    rcases eq_or_ne k 0 with rfl | h0
    · simp
    have := (Nat.mul_le_mul_right _ (show 2 ≤ q - 1 by omega)).trans_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero q h0)
    omega
  have h4 : ‖(k.factorial : ℚ_[q])‖ = qi q ^ padicValNat q k.factorial := by
    rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast k.factorial_ne_zero), Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_pow]
  rw [norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.prod_factorial_pos _ _).ne')), mul_one]
  refine (inv_natCast_pow_le_pow h3).trans ?_
  rw [← h4, hc, Nat.cast_mul]
  exact norm_mul_le_of_le_one_right le_rfl (IsUltrametricDist.norm_natCast_le_one _ _)
section
variable {E : Type} [NormedCommRing E] [NormedAlgebra ℚ_[q] E]
theorem norm_natCast_pow_mul_eq_inv_pow_mul (m : ℕ) (x : E) : ‖(q : E) ^ m * x‖ = qi q ^ m * ‖x‖ := by
  rw [← map_natCast (algebraMap ℚ_[q] E), ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
omit [NormedAlgebra ℚ_[q] E] in
theorem zero_of {x : E} (h : ∀ m, ‖x‖ ≤ qi q ^ m) : x = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) (qi1 (q := q))
  exact absurd (h m) (not_le.2 hm)
end

variable {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}
omit [Fintype κ] in
theorem sat_nat {V : Subring Y.A} (hV : Y.Sat V) {N : ℕ} (hN : N ≠ 0) {x : Y.A} (h1 : ‖x‖ ≤ 1) (hx : N * x ∈ V) : x ∈ V := by
  have h0 : (N : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 hN
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) (qi1 (q := q))
  have h2 : ∀ c : ℤ_[q], (c : ℚ_[q]) • (N * x) ∈ V := fun c => PadicInt.denseRange_intCast.induction_on c
    (hV.1.preimage (f := fun c : ℤ_[q] => (c : ℚ_[q]) • (N * x)) (continuous_subtype_val.smul continuous_const))
    fun k => by rw [PadicInt.coe_intCast, Int.cast_smul_eq_zsmul]; exact zsmul_mem hx k
  have h3 : (q : Y.A) ^ m * x ∈ V := by
    have := h2 ⟨q ^ m / N, by rw [norm_div, norm_pow, Padic.norm_p]; exact (div_le_one (norm_pos_iff.2 h0)).2 hm.le⟩
    rwa [← map_natCast (algebraMap ℚ_[q] Y.A), ← Algebra.smul_def, smul_smul, div_mul_cancel₀ _ h0, Algebra.smul_def, map_pow, map_natCast] at this
  clear hm
  induction m with
  | zero => simpa using h3
  | succ m ih => exact ih (hV.2.2 _ (by rw [norm_natCast_pow_mul_eq_inv_pow_mul]; exact mul_le_one₀ (qp1 m) (norm_nonneg _) h1) (by rwa [← mul_assoc, ← pow_succ']))
theorem fcases (P : Fin (g + g) → Prop) (h1 : ∀ k, P (zi k)) (h2 : ∀ k, P (wi k)) (s) : P s := Fin.addCases h1 h2 s
variable (h : Y.Ok)
include h
theorem unit {x : Y.A} (hx : x ≠ 0) : ∃ (c : ℚ) (y : Y.A), ‖y‖ = 1 ∧ x = (c : ℚ_[q]) • y := by
  obtain ⟨k, h1, h2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 hx) (q1 (q := q))
  have h0 : (0 : ℝ) < q := one_pos.trans q1
  have e : ‖(q : ℚ_[q]) ^ (k + 1) • x‖ = ((q : ℝ) ^ (k + 1))⁻¹ * ‖x‖ := by rw [norm_smul, norm_zpow, Padic.norm_p, inv_zpow]
  refine ⟨((q : ℚ) ^ (k + 1))⁻¹, (q : ℚ_[q]) ^ (k + 1) • x, ?_, ?_⟩
  · refine le_antisymm (by rw [e]; exact inv_mul_le_one_of_le₀ h2 (by positivity)) (not_lt.1 fun a => ?_)
    have := h.odd.2.2 _ a
    rw [e, inv_mul_le_iff₀ (by positivity), zpow_add_one₀ h0.ne', mul_inv_cancel_right₀ h0.ne'] at this
    exact absurd h1 (not_lt.2 this)
  · push_cast
    rw [inv_smul_smul₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero))]
theorem scale (η : Y.A →+ Y'.A) {c : ℝ} (hc : ∀ x, ‖x‖ ≤ 1 → ‖η x‖ ≤ c) (x) : ‖η x‖ ≤ c * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, y, hy, rfl⟩ := unit h hx
  rw [map_ratCast_smul η ℚ_[q] ℚ_[q], norm_smul, norm_smul, hy, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc y hy.le) (norm_nonneg _)
theorem dp_le {t : Fin r → Y.A} {a : Fin r → ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ qi q) (ht : ∀ s, a s ≠ 0 → ‖t s‖ ≤ ρ) {j m : ℕ}
    (hs : j + (m + (∑ s, a s - 1) / 2) ≤ ∑ s, a s) : ‖Y.dp t a‖ ≤ ρ ^ j * qi q ^ m := by
  haveI : NormOneClass Y.A := ⟨h.odd.2.1⟩
  have h1 : ‖∏ s, t s ^ a s‖ ≤ ρ ^ j * qi q ^ (m + (∑ s, a s - 1) / 2) := by
    refine (Finset.norm_prod_le _ _).trans (le_trans (Finset.prod_le_prod₀ (g := fun s => ρ ^ a s) (fun i _ => norm_nonneg _) fun s _ => ?_) ?_)
    · by_cases e : a s = 0
      · simp [e]
      · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (ht s e) _)
    · rw [Finset.prod_pow_eq_pow_sum]
      refine (pow_le_pow_of_le_one h0 (hρ.trans qi1.le) hs).trans ?_
      rw [pow_add]; gcongr
  rw [Amb.dp, norm_smul]
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
  rw [pow_add, ← mul_assoc (ρ ^ j), mul_left_comm]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg h0 _) (qp0 _)) (norm_inv_factorial_mul_pow_le h.odd.1 a)

end MumfordTateTateForms.LG.LevelRing.N
