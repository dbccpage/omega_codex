import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
variable {p : ℕ} [Fact p.Prime]
theorem one_add_pow_eq_binomial_mod_sq {R : Type} [Ring R] (x : R) (n : ℕ) : ∃ y, (1 + x) ^ n = 1 + n • x + x * x * y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n i =>
    obtain ⟨y, e⟩ := i
    exact ⟨n + y * (1 + x), by rw [pow_succ, e, succ_nsmul, mul_add (x * x) n, ← Nat.cast_comm, nsmul_eq_mul]; noncomm_ring⟩
theorem one_add_smul_pow_leading_term {R : Type} [Ring R] [Algebra ℤ_[p] R] (A : R) (k n : ℕ) : ∃ B : R, (1 + (p : ℤ_[p]) ^ (k + 2) • A) ^ p ^ n = 1 + (p : ℤ_[p]) ^ (k + n + 2) • (A + (p : ℤ_[p]) • B) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n i =>
    obtain ⟨B, e⟩ := i
    obtain ⟨y, f⟩ := one_add_pow_eq_binomial_mod_sq ((p : ℤ_[p]) ^ (k + n + 2) • (A + (p : ℤ_[p]) • B)) p
    refine ⟨B + (p : ℤ_[p]) ^ (k + n) • ((A + (p : ℤ_[p]) • B) * (A + (p : ℤ_[p]) • B) * y), ?_⟩
    rw [pow_succ p n, pow_mul, e, f, smul_mul_smul_comm, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    generalize (A + (p : ℤ_[p]) • B) * (A + (p : ℤ_[p]) • B) * y = C
    match_scalars <;> ring
theorem exists_matrix_eq_smul_of_dvd {d : ℕ} {q : ℤ_[p]} {A : Matrix (Fin d) (Fin d) ℤ_[p]} (h : ∀ i j, q ∣ A i j) : ∃ B : Matrix (Fin d) (Fin d) ℤ_[p], A = q • B := by
  choose B e using h
  exact ⟨B, Matrix.ext e⟩
theorem c9_holds : ProPGrothendieck.HyperbolicCurves.C9 := by
  classical
  intro p d _ E _ _ _ _ ρ _ cρ
  let L : ℕ →o Set (Matrix (Fin d) (Fin d) (ZMod p)) := ⟨fun k => {a | ∃ g, ∃ A : Matrix (Fin d) (Fin d) ℤ_[p], ρ g = 1 + (p : ℤ_[p]) ^ (k + 2) • A ∧ A.map PadicInt.toZMod = a}, monotone_nat_of_le_succ fun k => by
    rintro _ ⟨g, A, e, rfl⟩
    obtain ⟨B, f⟩ := one_add_smul_pow_leading_term (p := p) A k 1
    exact ⟨g ^ p ^ 1, _, by rw [map_pow, e, f], Matrix.ext fun i j => by simp⟩⟩
  obtain ⟨c, hc⟩ := WellFoundedGT.monotone_chain_condition L
  choose t D t1 t2 using fun a : L c => a.2
  refine ⟨(Set.finite_range t).toFinset, c + 2, fun m g hg => ?_⟩
  rw [Set.Finite.coe_toFinset]
  set H := Subgroup.closure ((· ^ p ^ m) '' Set.range t)
  have k : ∀ n : ℕ, ∃ u ∈ H, ∃ A : Matrix (Fin d) (Fin d) ℤ_[p], ρ (g * u⁻¹) = 1 + (p : ℤ_[p]) ^ (c + (m + n) + 2) • A := fun n => by
    induction n with
    | zero =>
      obtain ⟨A, e⟩ := exists_matrix_eq_smul_of_dvd hg
      exact ⟨1, one_mem _, A, by rw [inv_one, mul_one, show c + (m + 0) + 2 = m + (c + 2) by omega, ← e, add_sub_cancel]⟩
    | succ n i =>
      obtain ⟨u, hu, A, e⟩ := i
      let a : L c := ⟨A.map PadicInt.toZMod, (hc _ (Nat.le_add_right c (m + n))).ge ⟨_, A, e, rfl⟩⟩
      obtain ⟨B, f⟩ := one_add_smul_pow_leading_term (p := p) (D a) c (m + n)
      obtain ⟨C, w⟩ := exists_matrix_eq_smul_of_dvd (q := p) (A := A - D a) fun i j => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun (congrFun (t2 a) i) j).symm
      rw [← t1, ← map_pow] at f
      refine ⟨t a ^ p ^ (m + n) * u, mul_mem (by rw [pow_add, pow_mul]; exact pow_mem (Subgroup.subset_closure (Set.mem_image_of_mem (· ^ p ^ m) (Set.mem_range_self a))) _) hu, (C - B) * ρ (t a ^ p ^ (m + n))⁻¹, ?_⟩
      rw [mul_inv_rev, ← mul_assoc, map_mul, e, ← smul_mul_assoc, ← (map_mul ρ _ _).symm.trans ((congrArg ρ (mul_inv_cancel (t a ^ p ^ (m + n)))).trans ρ.map_one), ← add_mul,
        ← map_mul, mul_inv_cancel, map_one, f, sub_eq_iff_eq_add.1 w]
      congr 1
      match_scalars <;> ring
  choose u hu A e using k
  show ρ g ∈ ρ '' H.topologicalClosure
  refine (H.isClosed_topologicalClosure.isCompact.image cρ).isClosed.mem_of_tendsto (f := fun n => ρ (u n)) (b := atTop) (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
    (.of_forall fun n => ⟨_, H.le_topologicalClosure (hu n), rfl⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p])) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl))
  rw [← inv_mul_cancel_right g (u n), map_mul, e, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply, sub_add_cancel_left, norm_neg, Matrix.smul_apply, smul_eq_mul,
    show c + (m + n) + 2 = n + (c + m + 2) by omega, pow_add, mul_assoc, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
end ProPGrothendieck.HyperbolicCurves
