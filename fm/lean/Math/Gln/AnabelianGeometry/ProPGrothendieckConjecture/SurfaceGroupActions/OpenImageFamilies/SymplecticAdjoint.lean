import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SeriesGrowthTranscendence Filter
open scoped Matrix Topology
section
variable {R : Type} [CommRing R] {g : ℕ}
def symplecticAdjoint₂ (A : Matrix (Ix g) (Ix g) R) : Matrix (Ix g) (Ix g) R := -(Matrix.J (Fin g) R * Aᵀ * Matrix.J (Fin g) R)
theorem sy_eq_neg_dotProduct_J_mulVec (u v : Ix g → R) : sy u v = -(u ⬝ᵥ (Matrix.J (Fin g) R *ᵥ v)) := by
  simp [sy, Matrix.J, dotProduct, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, sub_eq_neg_add, Finset.sum_add_distrib]
theorem symplecticForm_mulVec_eq_symplecticAdjoint (A : Matrix (Ix g) (Ix g) R) (v w : Ix g → R) : sy (A *ᵥ v) w = sy v (symplecticAdjoint₂ A *ᵥ w) := by
  rw [sy_eq_neg_dotProduct_J_mulVec, sy_eq_neg_dotProduct_J_mulVec, Matrix.mulVec_mulVec, symplecticAdjoint₂, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.J_squared, Matrix.neg_mul, Matrix.neg_mul, neg_neg, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
theorem matrix_ext_of_symplecticForm_mulVec {A B : Matrix (Ix g) (Ix g) R} (h : ∀ v w, sy v (A *ᵥ w) = sy v (B *ᵥ w)) : A = B := by
  have : Matrix.J (Fin g) R * A = Matrix.J (Fin g) R * B := by
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [sy_eq_neg_dotProduct_J_mulVec, sy_eq_neg_dotProduct_J_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
    simpa using this
  have h2 := congrArg (Matrix.J (Fin g) R * ·) this
  simpa [← Matrix.mul_assoc, Matrix.J_squared] using h2
theorem symplecticForm_add_right (u v w : Ix g → R) : sy u (v + w) = sy u v + sy u w := by simp [sy_eq_neg_dotProduct_J_mulVec, Matrix.mulVec_add, add_comm]
theorem preserves_symplecticForm_iff_adjoint_mul_eq_one {A : Matrix (Ix g) (Ix g) R} : (∀ v w, sy (A *ᵥ v) (A *ᵥ w) = sy v w) ↔ symplecticAdjoint₂ A * A = 1 := by
  simp only [symplecticForm_mulVec_eq_symplecticAdjoint, Matrix.mulVec_mulVec]
  exact ⟨fun h => matrix_ext_of_symplecticForm_mulVec fun v w => by rw [h, Matrix.one_mulVec], fun h v w => by rw [h, Matrix.one_mulVec]⟩
theorem lie_symplecticForm_skew_of_adjoint_add_eq_zero {A : Matrix (Ix g) (Ix g) R} (h : symplecticAdjoint₂ A + A = 0) (v w : Ix g → R) : sy (A *ᵥ v) w + sy v (A *ᵥ w) = 0 := by
  rw [symplecticForm_mulVec_eq_symplecticAdjoint, ← symplecticForm_add_right, ← Matrix.add_mulVec, h]; simp [sy]
theorem symplecticAdjoint_symplecticAdjoint (A : Matrix (Ix g) (Ix g) R) : symplecticAdjoint₂ (symplecticAdjoint₂ A) = A := by
  simp [symplecticAdjoint₂, Matrix.transpose_mul, Matrix.J_transpose, Matrix.mul_assoc, Matrix.J_squared]
  simp [← Matrix.mul_assoc, Matrix.J_squared]
theorem symplecticAdjoint_map {S : Type} [CommRing S] (f : R →+* S) (A : Matrix (Ix g) (Ix g) R) : symplecticAdjoint₂ (A.map f) = (symplecticAdjoint₂ A).map f := by
  simp [symplecticAdjoint₂, Matrix.map_neg, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J]
def symplecticAdjointLinear : Matrix (Ix g) (Ix g) R →ₗ[R] Matrix (Ix g) (Ix g) R where
  toFun := symplecticAdjoint₂
  map_add' A B := by simp [symplecticAdjoint₂, Matrix.mul_add, Matrix.add_mul, add_comm]
  map_smul' a A := by simp [symplecticAdjoint₂]
theorem symplecticAdjoint_one_add_smul (q : R) (Y : Matrix (Ix g) (Ix g) R) : symplecticAdjoint₂ (1 + q • Y) = 1 + q • symplecticAdjoint₂ Y := by
  simp [symplecticAdjoint₂, Matrix.mul_add, Matrix.add_mul, Matrix.J_squared, add_comm]
end
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : Submonoid (Matrix ι ι ℤ_[p])}
theorem one_add_smul_mem_of_mul_self_eq_zero (hG : IsClosed (G : Set (Matrix ι ι ℤ_[p]))) {N : Matrix ι ι ℤ_[p]} (h : N * N = 0) (h1 : 1 + N ∈ G) (s : ℤ_[p]) : 1 + s • N ∈ G := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => 1 + s • N ∈ G) s (hG.preimage (by fun_prop)) fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    convert G.mul_mem ih h1 using 1
    simp [add_mul, mul_add, add_smul, h, add_assoc]
theorem exists_one_add_smul_add_sq_smul_mem_of_mem_span (hG : IsClosed (G : Set (Matrix ι ι ℤ_[p]))) {X : Matrix ι ι ℤ_[p]} (hX : X ∈ Submodule.span ℤ_[p] {N | N * N = 0 ∧ 1 + N ∈ G}) :
    ∀ s : ℤ_[p], ∃ W : Matrix ι ι ℤ_[p], 1 + s • X + s ^ 2 • W ∈ G := by
  induction hX using Submodule.span_induction with
  | mem N h => exact fun s => ⟨0, by simpa using one_add_smul_mem_of_mul_self_eq_zero hG h.1 h.2 s⟩
  | zero => exact fun s => ⟨0, by simp⟩
  | add X X' _ _ h h' =>
    intro s
    obtain ⟨W, h⟩ := h s
    obtain ⟨W', h'⟩ := h' s
    refine ⟨W + W' + (X + s • W) * (X' + s • W'), ?_⟩
    convert G.mul_mem h h' using 1
    simp only [add_mul, mul_add, smul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  | smul a X _ h =>
    intro s
    obtain ⟨W, h⟩ := h (s * a)
    exact ⟨a ^ 2 • W, by simpa [smul_smul, mul_pow] using h⟩
omit [Fintype ι] [DecidableEq ι] in
theorem exists_integral_multiple_mem_span (S : Set (Matrix ι ι ℤ_[p])) {A : Matrix ι ι ℚ_[p]} (hA : A ∈ Submodule.span ℚ_[p] {N | ∃ N₀ ∈ S, N = N₀.map (↑)}) :
    ∃ (c : ℤ_[p]) (X : _), c ≠ 0 ∧ X ∈ Submodule.span ℤ_[p] S ∧ ∀ i j, (c : ℚ_[p]) * A i j = X i j := by
  induction hA using Submodule.span_induction with
  | mem N h =>
    obtain ⟨N, h, rfl⟩ := h
    exact ⟨1, N, one_ne_zero, Submodule.subset_span h, fun i j => one_mul _⟩
  | zero => exact ⟨1, 0, one_ne_zero, zero_mem _, by simp⟩
  | add A A' _ _ h h' =>
    obtain ⟨c, X, h1, h2, h3⟩ := h
    obtain ⟨c', X', h1', h2', h3'⟩ := h'
    refine ⟨c * c', c' • X + c • X', mul_ne_zero h1 h1', add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h2'), fun i j => ?_⟩
    simp [← h3, ← h3']; ring
  | smul a A _ h =>
    obtain ⟨c, X, h1, h2, h3⟩ := h
    obtain ⟨⟨x, y⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) a
    refine ⟨c * y, x • X, mul_ne_zero h1 (nonZeroDivisors.coe_ne_zero y), Submodule.smul_mem _ _ h2, fun i j => ?_⟩
    have : a * (y : ℤ_[p]) = x := hy
    simp [← h3, ← this]; ring
theorem exists_prime_pow_smul_mem_of_forall_smul_mem {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] (L K : Submodule ℤ_[p] M) (h : ∀ Y ∈ K, ∃ c : ℤ_[p], c ≠ 0 ∧ c • Y ∈ L) :
    ∃ k : ℕ, ∀ Y ∈ K, (p : ℤ_[p]) ^ k • Y ∈ L := by
  classical
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian K
  choose! c h1 h2 using h
  have h0 : ∏ y ∈ s, c y ≠ 0 := Finset.prod_ne_zero_iff.2 fun y hy => h1 y (Submodule.subset_span hy)
  have hd : ∏ y ∈ s, c y ∣ (p : ℤ_[p]) ^ (∏ y ∈ s, c y).valuation := by
    conv_lhs => rw [PadicInt.unitCoeff_spec h0]
    exact (Units.isUnit _).mul_left_dvd.2 dvd_rfl
  refine ⟨(∏ y ∈ s, c y).valuation, fun Y hY => ?_⟩
  refine (Submodule.span_le (p := L.comap ((p : ℤ_[p]) ^ (∏ y ∈ s, c y).valuation • LinearMap.id)).2 fun y hy => ?_) hY
  obtain ⟨d, hd⟩ := (Finset.dvd_prod_of_mem c hy).trans hd
  simpa [hd, mul_comm (c y), mul_smul] using L.smul_mem d (h2 y (Submodule.subset_span hy))
theorem openOfUnipotentElements_holds : ProPGrothendieck.SurfaceActionWeightCriterion.OpenOfUnipotentElements := by
  intro p g _ G hp hG hS hL
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ := exists_prime_pow_smul_mem_of_forall_smul_mem (Submodule.span ℤ_[p] {N | N * N = 0 ∧ 1 + N ∈ G}) (LinearMap.ker (symplecticAdjointLinear + LinearMap.id)) fun Y hY => by
    have h1 : symplecticAdjoint₂ Y + Y = 0 := hY
    obtain ⟨c, X, h2, h3, h4⟩ := exists_integral_multiple_mem_span {N | N * N = 0 ∧ 1 + N ∈ G} (A := Y.map PadicInt.Coe.ringHom) (by
      simpa only [Set.mem_ofPred_eq, and_assoc] using hL _ (lie_symplecticForm_skew_of_adjoint_add_eq_zero (by rw [symplecticAdjoint_map, ← Matrix.map_add _ (map_add _), h1]; simp)))
    refine ⟨c, h2, ?_⟩
    convert h3 using 1
    ext i j : 1
    exact PadicInt.ext ((PadicInt.coe_mul _ _).trans (h4 i j))
  obtain ⟨t, ht⟩ : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, ← Nat.cast_ofNat, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out Nat.prime_two).2 hp
  have step : ∀ (m : ℕ) (A Y : Matrix (Ix g) (Ix g) ℤ_[p]), symplecticAdjoint₂ A * A = 1 → A = 1 + (p : ℤ_[p]) ^ (2 * k + 1 + m) • Y →
      ∃ B ∈ G, ∃ Y', B * A = 1 + (p : ℤ_[p]) ^ (2 * k + 1 + (m + 1)) • Y' := by
    rintro m _ Y h rfl
    have h1 : symplecticAdjoint₂ Y = -Y - (p : ℤ_[p]) ^ (2 * k + 1 + m) • (symplecticAdjoint₂ Y * Y) := by
      apply smul_right_injective _ (pow_ne_zero (2 * k + 1 + m) p0)
      rw [symplecticAdjoint_one_add_smul] at h
      simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm] at h
      beta_reduce
      linear_combination (norm := module) h
    obtain ⟨W, hW⟩ := exists_one_add_smul_add_sq_smul_mem_of_mem_span hG (hk (Y - symplecticAdjoint₂ Y) (by
      rw [LinearMap.mem_ker, LinearMap.add_apply, map_sub]
      change symplecticAdjoint₂ _ - symplecticAdjoint₂ _ + _ = _
      simp [symplecticAdjoint_symplecticAdjoint])) (-(p : ℤ_[p]) ^ (k + 1 + m) * (t⁻¹ : ℤ_[p]ˣ))
    refine ⟨_, hW, ?_⟩
    generalize symplecticAdjoint₂ Y * Y = U at h1
    have h2 : ((t⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * 2 = 1 := by rw [← ht]; simp
    generalize ((t⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = h at h2
    rw [h1]
    refine ⟨(p : ℤ_[p]) ^ m • ((h ^ 2 • W - (h * p ^ (2 * k)) • U) * (1 + (p : ℤ_[p]) ^ (2 * k + 1 + m) • Y) - (p : ℤ_[p]) ^ (2 * k) • (Y * Y)), ?_⟩
    simp only [add_mul, mul_add, sub_mul, neg_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> first | ring1 | linear_combination -(p : ℤ_[p]) ^ (2 * k + 1 + m) * h2 | linear_combination -((p : ℤ_[p]) ^ (2 * k + 1 + m)) ^ 2 * h2
  refine ⟨2 * k + 1, fun A hA hd => ?_⟩
  choose Y hY using hd
  have e : A = 1 + (p : ℤ_[p]) ^ (2 * k + 1) • Matrix.of Y := by
    rw [← sub_eq_iff_eq_add']
    ext i j : 1
    simpa using hY i j
  rw [preserves_symplecticForm_iff_adjoint_mul_eq_one] at hA
  have hA' : symplecticAdjoint₂ (symplecticAdjoint₂ A) * symplecticAdjoint₂ A = 1 := by rw [symplecticAdjoint_symplecticAdjoint]; exact mul_eq_one_comm.1 hA
  have all : ∀ m : ℕ, ∃ B ∈ G, ∃ Y', B * symplecticAdjoint₂ A = 1 + (p : ℤ_[p]) ^ (2 * k + 1 + m) • Y' := by
    intro m
    induction m with
    | zero => exact ⟨1, G.one_mem, _, by rw [e, symplecticAdjoint_one_add_smul, one_mul]⟩
    | succ m ih =>
      obtain ⟨B, hB, Y', h⟩ := ih
      obtain ⟨B', hB', Y'', h'⟩ := step m _ _ (preserves_symplecticForm_iff_adjoint_mul_eq_one.1 fun v w => by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS B hB, preserves_symplecticForm_iff_adjoint_mul_eq_one.2 hA']) h
      exact ⟨B' * B, G.mul_mem hB' hB, Y'', by rw [mul_assoc, h']⟩
  choose B hB Z hZ using all
  have hb : ∀ m, B m = A + (p : ℤ_[p]) ^ m • (p : ℤ_[p]) ^ (2 * k + 1) • (Z m * A) := fun m => by
    rw [← mul_one (B m), ← hA, ← mul_assoc, hZ, add_mul, one_mul, smul_mul_assoc, smul_smul, ← pow_add, add_comm m]
  refine hG.mem_of_tendsto (b := atTop) (f := B) (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_) (.of_forall hB)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p])) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl))
  rw [hb, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
end ProPGrothendieck.SurfaceActionWeightCriterion
