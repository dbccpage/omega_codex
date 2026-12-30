import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.ZariskiClosure

noncomputable section
namespace ProPGrothendieck.SurfaceZariskiDensity
open ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.A (tv)
open scoped Matrix Topology Classical
variable {p g : ℕ} [Fact p.Prime]
def TangentVectorSubmodule (G : Submonoid (Matrix (Ix g) (Ix g) ℤ_[p])) : Submodule ℤ_[p] (Matrix (Ix g) (Ix g) ℤ_[p]) where
  carrier := {X | ∀ s : ℤ_[p], ∃ W : Matrix (Ix g) (Ix g) ℤ_[p], 1 + s • X + s ^ 2 • W ∈ G}
  zero_mem' s := ⟨0, by simp⟩
  add_mem' {X X'} h h' s := by
    obtain ⟨W, h⟩ := h s
    obtain ⟨W', h'⟩ := h' s
    refine ⟨W + W' + (X + s • W) * (X' + s • W'), ?_⟩
    convert G.mul_mem h h' using 1
    simp only [add_mul, mul_add, smul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  smul_mem' a X h s := by
    obtain ⟨W, h⟩ := h (s * a)
    exact ⟨a ^ 2 • W, by simpa [smul_smul, mul_pow] using h⟩
theorem containsCongruenceSubgroup_of_tangent_span (G : Submonoid (Matrix (Ix g) (Ix g) ℤ_[p])) (hp : p ≠ 2) (hG : IsClosed (G : Set (Matrix (Ix g) (Ix g) ℤ_[p]))) (hS : ∀ A ∈ G, ∀ v w, sy (A *ᵥ v) (A *ᵥ w) = sy v w)
    (hL : ∀ A : Matrix (Ix g) (Ix g) ℚ_[p], symplecticAdjoint₂ A + A = 0 → A ∈ Submodule.span ℚ_[p] {N | ∃ N₀ ∈ (TangentVectorSubmodule G : Set (Matrix (Ix g) (Ix g) ℤ_[p])), N = N₀.map (↑)}) : ContainsSymplecticCongruenceSubgroup (G : Set (Matrix (Ix g) (Ix g) ℤ_[p])) := by
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ := exists_prime_pow_smul_mem_of_forall_smul_mem (TangentVectorSubmodule G) (LinearMap.ker (symplecticAdjointLinear + LinearMap.id)) fun Y hY => by
    have h1 : symplecticAdjoint₂ Y + Y = 0 := hY
    obtain ⟨c, X, h2, h3, h4⟩ := exists_integral_multiple_mem_span _ (hL (Y.map PadicInt.Coe.ringHom) (by rw [symplecticAdjoint_map, ← Matrix.map_add _ (map_add _), h1]; simp))
    refine ⟨c, h2, ?_⟩
    rw [Submodule.span_eq] at h3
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
    obtain ⟨W, hW⟩ := (hk (Y - symplecticAdjoint₂ Y) (by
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
theorem padicInt_eq_zero_of_forall_pow_dvd₂ {z : ℤ_[p]} (h : ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ z) : z = 0 :=
  by_contra fun n => (FiniteMultiplicity.of_prime_left PadicInt.prime_p n).elim fun _ a => a (h _)
theorem exists_ne_zero_log_tangent_of_sq_dvd_sub_one (G : Submonoid (Matrix (Ix g) (Ix g) ℤ_[p])) {A} (hA : A ∈ G) (h1 : A ≠ 1) (h2 : ∀ i j, (p : ℤ_[p]) ^ 2 ∣ (A - 1) i j) : ∃ X ∈ TangentVectorSubmodule G, X ≠ 0 := by
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨r, r1, r2⟩ : ∃ r, (∀ i j, (p : ℤ_[p]) ^ (r + 2) ∣ (A - 1) i j) ∧ ¬ ∀ i j, (p : ℤ_[p]) ^ (r + 1 + 2) ∣ (A - 1) i j := by
    by_contra c
    have : ∀ r i j, (p : ℤ_[p]) ^ (r + 2) ∣ (A - 1) i j := fun r => Nat.rec h2 (fun r a => by_contra fun b => c ⟨r, a, b⟩) r
    exact h1 (sub_eq_zero.1 (Matrix.ext fun i j => padicInt_eq_zero_of_forall_pow_dvd₂ fun m => (pow_dvd_pow _ (by omega)).trans (this m i j)))
  have st : ∀ m Z, A ^ p ^ m = 1 + (p : ℤ_[p]) ^ (r + 2 + m) • Z → ∃ W, A ^ p ^ (m + 1) = 1 + (p : ℤ_[p]) ^ (r + 2 + (m + 1)) • (Z + (p : ℤ_[p]) ^ (m + 1) • W) := fun m Z h => by
    obtain ⟨W, e⟩ := exists_one_add_smul_pow_eq_add_sq_smul ((p : ℤ_[p]) ^ (r + 2 + m)) Z p
    refine ⟨(p : ℤ_[p]) ^ r • W, ?_⟩
    rw [pow_succ p, pow_mul, h, e]
    match_scalars <;> ring1
  have ex : ∀ m, ∃ Z, A ^ p ^ m = 1 + (p : ℤ_[p]) ^ (r + 2 + m) • Z := fun m => by
    induction m with
    | zero =>
      choose Y hY using r1
      refine ⟨Matrix.of Y, ?_⟩
      rw [pow_zero, pow_one, ← sub_eq_iff_eq_add']
      exact Matrix.ext hY
    | succ m ih => exact ih.elim fun Z h => (st m Z h).elim fun W e => ⟨_, e⟩
  have : CompactSpace (Matrix (Ix g) (Ix g) ℤ_[p]) := inferInstanceAs (CompactSpace (Ix g → Ix g → ℤ_[p]))
  let C : ℕ → Set (Matrix (Ix g) (Ix g) ℤ_[p]) := fun m => Prod.fst '' {x : _ × Matrix (Ix g) (Ix g) ℤ_[p] | A ^ p ^ m = 1 + (p : ℤ_[p]) ^ (r + 2 + m) • (x.1 + (p : ℤ_[p]) ^ (m + 1) • x.2)}
  have cl : ∀ m, IsClosed (C m) := fun m => isClosedMap_fst_of_compactSpace _ (isClosed_eq continuous_const (by fun_prop))
  obtain ⟨Y, hY⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C (fun m => by
    rintro _ ⟨⟨Y, W⟩, h, rfl⟩
    obtain ⟨Z, a⟩ := ex m
    obtain ⟨U, b⟩ := st m Z a
    have := smul_right_injective _ (pow_ne_zero _ p0) (add_left_cancel (b.symm.trans h))
    refine ⟨(Y, (p : ℤ_[p]) • W - U), a.trans ?_, rfl⟩
    rw [eq_sub_of_add_eq this]
    match_scalars <;> ring1) (fun m => (ex m).imp fun Z h => ⟨(Z, 0), by simpa using h, rfl⟩) (cl 0).isCompact cl
  have hY : ∀ m, ∃ W, A ^ p ^ m = 1 + (p : ℤ_[p]) ^ (r + 2 + m) • (Y + (p : ℤ_[p]) ^ (m + 1) • W) := fun m => by
    obtain ⟨⟨_, W⟩, h, rfl⟩ := Set.mem_iInter.1 hY m
    exact ⟨W, h⟩
  refine ⟨(p : ℤ_[p]) ^ (r + 2) • Y, fun s => ?_, fun z => r2 fun i j => ?_⟩
  · by_cases s0 : s = 0
    · exact ⟨0, by simp [s0]⟩
    obtain ⟨u, m, rfl⟩ : ∃ (u : ℤ_[p]ˣ) (m : ℕ), s = u * p ^ m := ⟨_, _, PadicInt.unitCoeff_spec s0⟩
    obtain ⟨W, h⟩ := hY m
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m u.1)
    obtain ⟨U, e⟩ := exists_one_add_smul_pow_eq_add_sq_smul ((p : ℤ_[p]) ^ (r + 2 + m)) (Y + (p : ℤ_[p]) ^ (m + 1) • W) (u.1.appr m)
    refine ⟨(u⁻¹ : ℤ_[p]ˣ).1 ^ 2 • (p : ℤ_[p]) ^ (r + 2) • ((p * u.1.appr m : ℤ_[p]) • W - c • Y + (p : ℤ_[p]) ^ (r + 2) • U), ?_⟩
    rw [smul_smul _ (_ ^ 2), ← mul_pow, mul_right_comm, Units.mul_inv, one_mul]
    convert G.pow_mem (G.pow_mem hA (p ^ m)) (u.1.appr m) using 1
    rw [h, e]
    generalize ((u.1.appr m : ℕ) : ℤ_[p]) = n at hc
    rw [sub_eq_iff_eq_add.1 hc]
    match_scalars <;> ring1
  · obtain ⟨W, h⟩ := hY 0
    rw [(smul_eq_zero_iff_right (pow_ne_zero _ p0)).1 z, pow_zero, pow_one] at h
    exact ⟨W i j, by rw [h]; simp; ring⟩
theorem containsCongruenceSubgroup_of_zariskiDense (G : Submonoid (Matrix (Ix g) (Ix g) ℤ_[p])) (hp : p ≠ 2) (hg : 0 < g) (hG : IsClosed (G : Set (Matrix (Ix g) (Ix g) ℤ_[p]))) (hS : ∀ A ∈ G, symplecticAdjoint₂ A * A = 1 ∧ symplecticAdjoint₂ A ∈ G)
    (hZ : ∀ A ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], A ∈ MatrixZariskiClosure (G : Set (Matrix (Ix g) (Ix g) ℤ_[p]))) : ContainsSymplecticCongruenceSubgroup (G : Set (Matrix (Ix g) (Ix g) ℤ_[p])) := by
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨s1, s2, s3, -⟩ := sp_holds₃ ℚ_[p] g fun _ => True
  have inf : (G : Set (Matrix (Ix g) (Ix g) ℤ_[p])).Infinite := fun fin => by
    let i : Fin g := ⟨0, hg⟩
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (fin.toFinset.image fun B => up B (.inl i) (.inr i))
    have := hZ _ ((s1 (Pi.single (.inl i) 1)).2.2 c) (∏ B ∈ fin.toFinset, (MvPolynomial.X (.inl i, .inr i) - MvPolynomial.C (up B (.inl i) (.inr i)))) fun B hB => by
      rw [map_prod]; exact Finset.prod_eq_zero (fin.mem_toFinset.2 hB) (by simp)
    rw [map_prod, Finset.prod_eq_zero_iff] at this
    obtain ⟨B, a, b⟩ := this
    refine hc (Finset.mem_image.2 ⟨B, a, ?_⟩)
    rw [map_sub, sub_eq_zero, MvPolynomial.eval_X, MvPolynomial.eval_C] at b
    rw [← b]
    simp [tv, Matrix.vecMulVec_apply, Matrix.J]
  obtain ⟨B, hB, B', hB', n, e⟩ := inf.exists_ne_map_eq_of_mapsTo (f := fun B => B.map (PadicInt.toZModPow 2)) (Set.mapsTo_univ _ _) Set.finite_univ
  obtain ⟨X, x1, x0⟩ := exists_ne_zero_log_tangent_of_sq_dvd_sub_one G (G.mul_mem (hS B hB).2 hB') (fun c => n (by rw [← mul_one B, ← c, ← mul_assoc, mul_eq_one_comm.1 (hS B hB).1, one_mul])) fun i j => by
    rw [← (hS B hB).1, ← mul_sub, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_left ?_ _
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
    exact (congrFun (congrFun e k) j).symm
  have x2 : symplecticAdjoint₂ X + X = 0 := Matrix.ext fun i j => padicInt_eq_zero_of_forall_pow_dvd₂ fun m => by
    obtain ⟨W, h⟩ := x1 (p ^ m)
    have := (hS _ h).1
    rw [add_assoc, sq, mul_smul, ← smul_add, symplecticAdjoint_one_add_smul] at this
    have a : symplecticAdjoint₂ (X + (p : ℤ_[p]) ^ m • W) = symplecticAdjoint₂ X + (p : ℤ_[p]) ^ m • symplecticAdjoint₂ W := (symplecticAdjointLinear.map_add _ _).trans (congrArg _ (symplecticAdjointLinear.map_smul _ _))
    have b : symplecticAdjoint₂ X + X = (p : ℤ_[p]) ^ m • -(W + symplecticAdjoint₂ W + symplecticAdjoint₂ (X + (p : ℤ_[p]) ^ m • W) * (X + (p : ℤ_[p]) ^ m • W)) := by
      apply smul_right_injective _ (pow_ne_zero m p0)
      rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm] at this
      generalize symplecticAdjoint₂ (X + (p : ℤ_[p]) ^ m • W) * (X + (p : ℤ_[p]) ^ m • W) = U at this ⊢
      rw [a] at this
      beta_reduce
      linear_combination (norm := module) this
    exact ⟨_, congrFun (congrFun b i) j⟩
  refine containsCongruenceSubgroup_of_tangent_span G hp hG (fun A a => preserves_symplecticForm_iff_adjoint_mul_eq_one.2 (hS A a).1) fun M hM => s3 _ (fun A a Y y => ?_) (up X) (Submodule.subset_span (by exact ⟨X, x1, rfl⟩))
    ⟨mem_sp_iff_symplecticAdjoint_add_eq_zero_for_lie.2 ((congrArg (· + _) (symplecticAdjoint_map _ _)).trans ((map_add up _ _).symm.trans (by rw [x2, map_zero]))), fun _ _ _ => ⟨trivial, trivial⟩⟩
    (fun c => x0 (Matrix.map_injective (f := PadicInt.Coe.ringHom) Subtype.val_injective (c.trans (map_zero up).symm))) M ⟨mem_sp_iff_symplecticAdjoint_add_eq_zero_for_lie.2 hM, fun _ _ _ => ⟨trivial, trivial⟩⟩
  generalize hN : Submodule.span ℚ_[p] {N : Matrix (Ix g) (Ix g) ℚ_[p] | ∃ N₀ ∈ (TangentVectorSubmodule G : Set (Matrix (Ix g) (Ix g) ℤ_[p])), N = N₀.map (↑)} = N at y ⊢
  have ad : ∀ T ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], T * Y * symplecticAdjoint₂ T ∈ N := fun T t => by
    rw [← hN] at y
    induction y using Submodule.span_induction with
    | zero => simp
    | add a b _ _ c d => simpa [mul_add, add_mul] using N.add_mem c d
    | smul c a _ d => simpa using N.smul_mem c d
    | mem _ y =>
      obtain ⟨Y, y, rfl⟩ := y
      by_contra c
      obtain ⟨φ, a, b⟩ := Submodule.exists_dual_map_eq_bot_of_notMem c inferInstance
      let V := Matrix.mvPolynomialX (Ix g) (Ix g) ℚ_[p]
      have e : ∀ D : Matrix (Ix g) (Ix g) ℚ_[p], MvPolynomial.eval (fun x : Ix g × Ix g => D x.1 x.2)
          (∑ i, ∑ j, (V * (up Y).map MvPolynomial.C * symplecticAdjoint₂ V : Matrix (Ix g) (Ix g) (MvPolynomial (Ix g × Ix g) ℚ_[p])) i j * MvPolynomial.C (φ (Matrix.single i j 1))) = φ (D * up Y * symplecticAdjoint₂ D) := fun D => by
        have k : (V * (up Y).map MvPolynomial.C * symplecticAdjoint₂ V).map (MvPolynomial.eval fun x : Ix g × Ix g => D x.1 x.2) = D * up Y * symplecticAdjoint₂ D := by
          rw [Matrix.map_mul, Matrix.map_mul, ← symplecticAdjoint_map]
          congr 2 <;> ext i j <;> simp [V]
        rw [Matrix.matrix_eq_sum_single (D * up Y * symplecticAdjoint₂ D), ← k]
        simp only [map_sum, map_mul, MvPolynomial.eval_C, Matrix.map_apply]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
      refine a ((e T).symm.trans (hZ T t _ fun C hC => (e _).trans (b.le ⟨_, hN ▸ Submodule.subset_span ⟨C * Y * symplecticAdjoint₂ C, fun s => ?_, ?_⟩, rfl⟩)))
      · obtain ⟨W, h⟩ := y s
        refine ⟨C * W * symplecticAdjoint₂ C, ?_⟩
        simpa [mul_add, add_mul, mul_eq_one_comm.1 (hS C hC).1] using G.mul_mem (G.mul_mem hC h) (hS C hC).2
      · change _ = up _
        rw [map_mul, map_mul]
        exact congrArg _ (symplecticAdjoint_map _ _)
  have := (s2 A a).1
  clear a
  rw [Ring.lie_def]
  induction this using Submodule.span_induction with
  | zero => simp
  | add a b _ _ c d => rw [add_mul, mul_add, add_sub_add_comm]; exact N.add_mem c d
  | smul c a _ d => rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact N.smul_mem c d
  | mem _ h =>
    obtain ⟨v, -, rfl⟩ := h
    have i : symplecticAdjoint₂ (tv v) = -tv v := eq_neg_of_add_eq_zero_left (mem_sp_iff_symplecticAdjoint_add_eq_zero_for_lie.1 ((s1 v).1 fun _ _ => trivial).1)
    have := N.smul_mem (2⁻¹ : ℚ_[p]) (N.sub_mem (ad _ ((s1 v).2.2 1)) (ad _ ((s1 v).2.2 (-1))))
    rw [symplecticAdjoint_one_add_smul, symplecticAdjoint_one_add_smul, i] at this
    convert this using 1
    simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_neg]
    module
end ProPGrothendieck.SurfaceZariskiDensity
