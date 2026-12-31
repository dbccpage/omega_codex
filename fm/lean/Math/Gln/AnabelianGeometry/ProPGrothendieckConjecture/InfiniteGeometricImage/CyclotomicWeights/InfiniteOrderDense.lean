import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix
section
variable {S : Type} [CommRing S] (q : ℕ) (b : S)
theorem exists_one_add_sq_mul_pow_eq (k : ℕ) : ∃ c, (1 + (q : S) ^ 2 * b) ^ k = 1 + (q : S) ^ 2 * c := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k i => exact i.elim fun c h => ⟨c + b + (q : S) ^ 2 * c * b, by rw [pow_succ, h]; ring⟩
theorem exists_geom_sum_one_add_sq_mul_eq : ∃ c, ∑ k ∈ Finset.range q, (1 + (q : S) ^ 2 * b) ^ k = (q : S) * (1 + q * c) := by
  choose c h using exists_one_add_sq_mul_pow_eq q b
  exact ⟨∑ k ∈ Finset.range q, c k, by simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring⟩
theorem exists_one_add_sq_mul_pow_pow_sub_one_eq (i : ℕ) : ∃ c, (1 + (q : S) ^ 2 * b) ^ q ^ i - 1 = (q : S) ^ i * ((1 + q * c) * ((q : S) ^ 2 * b)) := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i h =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨b', hb⟩ := exists_one_add_sq_mul_pow_eq q b (q ^ i)
    obtain ⟨c', hc'⟩ := exists_geom_sum_one_add_sq_mul_eq q b'
    refine ⟨c' + c + q * c' * c, ?_⟩
    rw [pow_succ q i, pow_mul, ← geom_sum_mul, hc, hb, hc']
    ring
end
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
abbrev integralMatrixCoe : Matrix (Fin m) (Fin m) ℤ_[p] →+* Matrix (Fin m) (Fin m) ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
theorem integralMatrixCoe_pow_pow_sub_one_eq_smul (b : Matrix (Fin m) (Fin m) ℤ_[p]) (i : ℕ) : ∃ c, integralMatrixCoe (1 + (p : Matrix (Fin m) (Fin m) ℤ_[p]) ^ 2 * b) ^ p ^ i - 1 = (p : ℚ_[p]) ^ i • (integralMatrixCoe (1 + p * c) * (integralMatrixCoe (1 + (p : Matrix (Fin m) (Fin m) ℤ_[p]) ^ 2 * b) - 1)) := by
  obtain ⟨c, h⟩ := exists_one_add_sq_mul_pow_pow_sub_one_eq (S := Polynomial ℤ) p Polynomial.X i
  refine ⟨Polynomial.aeval b c, ?_⟩
  have := congrArg integralMatrixCoe (congrArg (Polynomial.aeval b) h)
  simp only [map_sub, map_pow, map_add, map_one, map_mul, map_natCast, Polynomial.aeval_X] at this
  have e : ∀ X : Matrix (Fin m) (Fin m) ℚ_[p], (p : ℚ_[p]) ^ i • X = (p : Matrix (Fin m) (Fin m) ℚ_[p]) ^ i * X := fun X => by rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [map_add, map_add, map_mul, map_mul, map_pow, map_one, map_natCast, this, add_sub_cancel_left, e]
theorem norm_integralMatrixCoe_mulVec_le (c : Matrix (Fin m) (Fin m) ℤ_[p]) (y : Fin m → ℚ_[p]) : ‖integralMatrixCoe c *ᵥ y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun a => show ‖∑ j, ((c a j : ℤ_[p]) : ℚ_[p]) * y j‖ ≤ _ from IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg y) fun j _ => by
    rw [norm_mul]
    exact (mul_le_mul (PadicInt.norm_le_one (c a j)) (norm_le_pi_norm y j) (norm_nonneg _) zero_le_one).trans (one_mul _).le
section
variable {A L : Matrix (Fin m) (Fin m) ℚ_[p]} (t : Tendsto (fun i : ℕ => ((p : ℚ_[p]) ^ i)⁻¹ • (A ^ p ^ i - 1)) atTop (𝓝 L)) (hA : ∃ b, A = integralMatrixCoe (1 + (p : Matrix (Fin m) (Fin m) ℤ_[p]) ^ 2 * b))
include t hA
theorem sub_one_mulVec_eq_zero_of_log_mulVec (x : Fin m → ℚ_[p]) (z : L *ᵥ x = 0) : (A - 1) *ᵥ x = 0 := by
  obtain ⟨b, rfl⟩ := hA
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  generalize hy : (integralMatrixCoe (1 + (p : Matrix (Fin m) (Fin m) ℤ_[p]) ^ 2 * b) - 1) *ᵥ x = y
  have h : ∀ i : ℕ, ‖(((p : ℚ_[p]) ^ i)⁻¹ • (integralMatrixCoe (1 + (p : Matrix (Fin m) (Fin m) ℤ_[p]) ^ 2 * b) ^ p ^ i - 1)) *ᵥ x - y‖ ≤ ‖(p : ℚ_[p])‖ * ‖y‖ := fun i => by
    obtain ⟨c, e⟩ := integralMatrixCoe_pow_pow_sub_one_eq_smul b i
    rw [e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ p0), one_smul, ← mulVec_mulVec, hy, map_add, map_one, map_mul, map_natCast, add_mulVec, one_mulVec, add_sub_cancel_left, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_mulVec, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_integralMatrixCoe_mulVec_le c y) (norm_nonneg _)
  have := le_of_tendsto (((((continuous_id.matrix_mulVec continuous_const).tendsto L).comp t).sub_const y).norm) (.of_forall h)
  rw [id, z, zero_sub, norm_neg] at this
  by_contra n
  exact absurd this (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 n) Padic.norm_p_lt_one))
omit hA in
theorem commute_sub_one : Commute L (A - 1) := by
  refine tendsto_nhds_unique (t.mul_const (A - 1)) ((t.const_mul (A - 1)).congr fun i => ?_)
  exact ((((Commute.refl A).pow_right _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).smul_right _ |>.eq
theorem sub_one_pow_eq_zero_of_log_pow_eq_zero (N : ℕ) (z : L ^ N = 0) : (A - 1) ^ N = 0 := by
  have : ∀ (N : ℕ) x, L ^ N *ᵥ x = 0 → (A - 1) ^ N *ᵥ x = 0 := fun N => by
    induction N with
    | zero => exact fun x h => h
    | succ N i =>
      intro x h
      rw [pow_succ, ← mulVec_mulVec]
      refine i _ ?_
      rw [mulVec_mulVec, ((commute_sub_one t).pow_left N).eq, ← mulVec_mulVec]
      exact sub_one_mulVec_eq_zero_of_log_mulVec t hA _ (by rw [mulVec_mulVec, ← pow_succ', h])
  exact toLin'.injective (LinearMap.ext fun x => (this N x (by rw [z, zero_mulVec])).trans (by simp))
end
theorem eventually_eq_one_add_prime_sq_mul : ∀ᶠ A : Matrix (Fin m) (Fin m) ℚ_[p] in 𝓝 1, ∃ b, A = integralMatrixCoe (1 + (p : Matrix (Fin m) (Fin m) ℤ_[p]) ^ 2 * b) := by
  have p0 : (p : ℚ_[p]) ^ 2 ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have : ∀ᶠ A : Matrix (Fin m) (Fin m) ℚ_[p] in 𝓝 1, ∀ a b, ‖((p : ℚ_[p]) ^ 2)⁻¹ * (A - 1) a b‖ < 1 := eventually_all.2 fun a => eventually_all.2 fun b =>
    ((continuous_const.mul ((continuous_id.sub continuous_const).matrix_elem a b)).norm.tendsto' 1 0 (by simp)).eventually_lt_const one_pos
  refine this.mono fun A h => ⟨.of fun a b => ⟨_, (h a b).le⟩, Matrix.ext fun a b => ?_⟩
  have e : ∀ X : Matrix (Fin m) (Fin m) ℚ_[p], (p : Matrix (Fin m) (Fin m) ℚ_[p]) ^ 2 * X = (p : ℚ_[p]) ^ 2 • X := fun X => by rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [map_add, map_one, map_mul, map_pow, map_natCast, e]
  show A a b = (1 : Matrix (Fin m) (Fin m) ℚ_[p]) a b + (p : ℚ_[p]) ^ 2 * (((p : ℚ_[p]) ^ 2)⁻¹ * (A - 1) a b)
  rw [mul_inv_cancel_left₀ p0, Matrix.sub_apply, add_sub_cancel]
theorem mem_closed_of_not_isOfFinOrder_mem {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [CommGroup A] (χ : G →* A) {s : G} (hs : ¬ IsOfFinOrder (χ s))
    (P : OpenNormalSubgroup G) {C : Set G} (c : IsClosed C) (h : ∀ e ∈ P, ¬ IsOfFinOrder (χ e) → e ∈ C) : ∀ e ∈ P, e ∈ C := by
  intro e m
  by_contra n
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (c.isOpen_compl.preimage (continuous_const_mul e)) (show e * 1 ∈ Cᶜ by rwa [mul_one])
  have nN := N.isNormal'
  have nP := P.isNormal'
  have := (N.toSubgroup ⊓ P.toSubgroup).quotient_finite_of_isOpen (N.isOpen.inter P.isOpen)
  have u := (N.toSubgroup ⊓ P.toSubgroup).pow_index_mem s
  refine hN u.1 (h _ (mul_mem m u.2) fun o => hs ?_)
  have f : IsOfFinOrder (χ e) := by_contra fun f => n (h e m f)
  have := f.inv.mul o
  rw [map_mul, inv_mul_cancel_left, map_pow] at this
  exact this.of_pow (Subgroup.index_ne_zero_of_finite)
end ProPGrothendieck.SO.S
