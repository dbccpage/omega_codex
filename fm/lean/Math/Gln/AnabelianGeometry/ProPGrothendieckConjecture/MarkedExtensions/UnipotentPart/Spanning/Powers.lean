import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology
theorem one_add_smul_pow_eq_add_sq_smul {R A : Type} [CommRing R] [Ring A] [Algebra R A] (t : R) (B : A) (n : ℕ) : ∃ C : A, (1 + t • B) ^ n = 1 + (n * t) • B + t ^ 2 • C := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨C + (n : R) • (B * B) + t • (C * B), ?_⟩
    rw [pow_succ, h]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Nat.cast_succ]
    module
theorem closedSubgroupChains_holds : ClosedSubgroupChains := by
  intro p _ G _ _ _ d ρ H _ c a cl
  let ι : Matrix (Fin d) (Fin d) ℤ_[p] →+* Matrix (Fin d) (Fin d) ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
  let r : Matrix (Fin d) (Fin d) ℤ_[p] →+* Matrix (Fin d) (Fin d) (ZMod p) := PadicInt.toZMod.mapMatrix
  have hr : ∀ B B', r B = r B' ↔ ∃ D, B = B' + (p : ℤ_[p]) • D := fun B B' => ⟨fun h => by
    have : ∀ i j, ∃ z, B i j - B' i j = p * z := fun i j => by
      rw [← dvd_def, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact congrFun (congrFun h i) j
    choose D hD using this
    exact ⟨.of D, Matrix.ext fun i j => eq_add_of_sub_eq' (hD i j)⟩, by
    rintro ⟨D, rfl⟩
    ext i j
    simp [r]⟩
  let L : ℕ → G → _ → Prop := fun k x B => ρ x = ι (1 + (p : ℤ_[p]) ^ (k + 2) • B)
  let A : ℕ → ℕ → Set (Matrix (Fin d) (Fin d) (ZMod p)) := fun m k => {b | ∃ x ∈ H m, ∃ B, L k x B ∧ r B = b}
  have mo : ∀ m, Monotone (A m) := fun m => monotone_nat_of_le_succ fun k => by
    rintro _ ⟨x, h, B, e, rfl⟩
    obtain ⟨C, k'⟩ := one_add_smul_pow_eq_add_sq_smul ((p : ℤ_[p]) ^ (k + 2)) B p
    refine ⟨_, pow_mem h p, _, ?_, (hr _ _).2 ⟨(p : ℤ_[p]) ^ k • C, rfl⟩⟩
    change _ = _
    rw [map_pow, e, ← map_pow, k']
    congr 1
    module
  obtain ⟨M, hM⟩ := WellFoundedLT.antitone_chain_condition (f := fun m => ⋃ k, A m k) fun m n l => Set.iUnion_mono fun k b ⟨x, h, e⟩ => ⟨x, a l h, e⟩
  refine eventually_atTop.2 ⟨M, fun m l x hx => ?_⟩
  obtain ⟨K, hK⟩ := WellFoundedGT.monotone_chain_condition ⟨_, mo (m + 1)⟩
  have le : ∀ k, A m (K + k) ⊆ A (m + 1) (K + k) := fun k b h => by
    obtain ⟨j, h⟩ := Set.mem_iUnion.1 (((hM m l).symm.trans (hM (m + 1) (by omega))).le (Set.mem_iUnion.2 ⟨_, h⟩))
    exact mo _ le_self_add ((hK (K + j) le_self_add).ge (mo _ le_add_self h))
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have en : ∀ k B i j, ι (1 + (p : ℤ_[p]) ^ k • B) i j = (1 : Matrix _ _ ℚ_[p]) i j + p ^ k * B i j := fun k B i j => by
    rw [map_add, map_one]
    change _ + ((p ^ k * B i j : ℤ_[p]) : ℚ_[p]) = _
    push_cast
    rfl
  have nb : ∀ᶠ g in 𝓝 (1 : G), ∀ i j, ‖(ρ g - 1) i j / p ^ (K + 2)‖ < 1 := eventually_all.2 fun i => eventually_all.2 fun j =>
    (isOpen_lt ((((c.sub continuous_const).matrix_elem i j).div_const _).norm) continuous_const).mem_nhds (by simp)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 nb)
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨n, n0, -, hn⟩ := N.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
  let S : ℕ → Set G := fun k => H (m + 1) ∩ (fun y => ρ (y * x ^ n)) ⁻¹' Set.range fun B => ι (1 + (p : ℤ_[p]) ^ (K + k + 2) • B)
  have ne : ∀ k, (S k).Nonempty := fun k => by
    induction k with
    | zero =>
      refine ⟨1, one_mem _, .of fun i j => ⟨_, (interior_subset (hN hn) i j).le⟩, Matrix.ext fun i j => ?_⟩
      refine (en ..).trans ((congrArg _ (mul_div_cancel₀ _ (pow_ne_zero _ p0))).trans ?_)
      simp
    | succ k ih =>
      obtain ⟨y, hy, B, e⟩ := ih
      obtain ⟨z, hz, B', e', q⟩ := le k ⟨_, mul_mem (a m.le_succ hy) (pow_mem hx n), B, e.symm, rfl⟩
      obtain ⟨D, rfl⟩ := (hr _ _).1 q.symm
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
      obtain ⟨C, k'⟩ := one_add_smul_pow_eq_add_sq_smul ((p : ℤ_[p]) ^ (K + k + 2)) B' s
      rw [show (s : ℤ_[p]) = p - 1 from eq_sub_of_add_eq (by exact_mod_cast hs.symm)] at k'
      refine ⟨z ^ s * y, mul_mem (pow_mem hz s) hy, B' + D + (p : ℤ_[p]) ^ (K + k + 1) • (C + (((p : ℤ_[p]) - 1) • B' + (p : ℤ_[p]) ^ (K + k + 2) • C) * (B' + (p : ℤ_[p]) • D)), ?_⟩
      beta_reduce at e ⊢
      rw [mul_assoc, map_mul, ← e, map_pow, e', ← map_pow, k', ← map_mul]
      congr 1
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]
      module
  have : CompactSpace (Matrix (Fin d) (Fin d) ℤ_[p]) := Pi.compactSpace
  have cs : ∀ k, IsClosed (S k) := fun k => (cl _).inter (.preimage (by fun_prop) (isCompact_range (Continuous.matrix_map (f := Subtype.val) (by fun_prop) continuous_subtype_val)).isClosed)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S (fun k y ⟨h, B, e⟩ => ⟨h, (p : ℤ_[p]) • B, by
    simp only [← e, smul_smul, ← pow_succ]; rfl⟩) ne (cs 0).isCompact cs
  replace hy := Set.mem_iInter.1 hy
  have o : ρ (y * x ^ n) = 1 := Matrix.ext fun i j => sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one) fun k => by
    obtain ⟨B, e⟩ := (hy k).2
    beta_reduce at e
    rw [← e, en, add_sub_cancel_left, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (B i j).2).trans (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (by omega))))
  exact ⟨n, n0, y⁻¹, inv_mem (hy 0).1, by rw [← inv_mul_cancel_left y (x ^ n), map_mul, o, mul_one]⟩
end ProPGrothendieck.MarkedExtensions₂.B
