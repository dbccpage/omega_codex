import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CoveringStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Module Polynomial TensorProduct ProPGrothendieck.FourPuncturedLine.A
theorem nr_ring {R : Type} [Ring R] [Algebra ℚ R] {p m : ℕ} (p0 : p ≠ 0) {d i A : R} (h1 : d ^ p ^ (m + 1) = 1) (h2 : i * i = 1) (h3 : d * i * d = i)
    (hA : 2 * p * A = (p - ∑ k ∈ Finset.range p, (d ^ p ^ m) ^ k) * (1 + i)) : d * d ^ (p ^ (m + 1) - 1) = 1 ∧ i * d = d ^ (p ^ (m + 1) - 1) * i ∧
    A * A = A ∧ i * A = A ∧ (∑ k ∈ Finset.range p, (d ^ p ^ m) ^ k) * A = 0 ∧ Commute (d + d ^ (p ^ (m + 1) - 1)) A ∧ A ∈ Algebra.adjoin ℚ {d, i} := by
  have q0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p0
  have e1 : d * d ^ (p ^ (m + 1) - 1) = 1 := by rw [mul_pow_sub_one (pow_ne_zero _ p0), h1]
  have e2 : d ^ (p ^ (m + 1) - 1) * d = 1 := by rw [pow_sub_one_mul (pow_ne_zero _ p0), h1]
  have e3 : i * d = d ^ (p ^ (m + 1) - 1) * i := by nth_rw 2 [← h3]; rw [← mul_assoc, ← mul_assoc, e2, one_mul]
  have e4 : d * i = i * d ^ (p ^ (m + 1) - 1) := by nth_rw 2 [← h3]; rw [mul_assoc _ d, e1, mul_one]
  have k : ∀ n, d ^ n * i * d ^ n = i := fun n => by
    induction n with
    | zero => simp
    | succ n ih => nth_rw 1 [pow_succ]; rw [pow_succ', mul_assoc _ d, ← mul_assoc, mul_assoc _ _ d, h3, ih]
  have mF : ∑ k ∈ Finset.range p, (d ^ p ^ m) ^ k ∈ Algebra.adjoin ℚ {d} := sum_mem fun _ _ => pow_mem (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _) _
  set F := ∑ k ∈ Finset.range p, (d ^ p ^ m) ^ k with hF
  have cF : Commute d F := Algebra.commute_of_mem_adjoin_self mF
  have u1 : d ^ p ^ m * F = F := by
    have := mul_geom_sum (d ^ p ^ m) p
    rwa [← pow_mul, ← pow_succ, h1, sub_self, sub_mul, one_mul, sub_eq_zero] at this
  have u2 : ∀ n, (d ^ p ^ m) ^ n * F = F := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, u1, ih]
  have s : ∀ y : R, ∑ k ∈ Finset.range p, y = (p : ℚ) • y := fun y => by simp [← Nat.cast_smul_eq_nsmul ℚ, -nsmul_eq_mul]
  have FF : F * F = (p : ℚ) • F := by nth_rw 1 [hF]; rw [Finset.sum_mul, ← s]; exact Finset.sum_congr rfl fun n _ => u2 n
  have ci : Commute i F := smul_right_injective R q0 <| (show (p : ℚ) • (i * F) = F * (i * F) by
      nth_rw 2 [hF]; rw [Finset.sum_mul, ← s]
      exact Finset.sum_congr rfl fun n _ => by nth_rw 2 [← u2 n]; rw [← mul_assoc, ← mul_assoc, ← pow_mul, k]).trans <| by
    simp only
    rw [← mul_assoc]; nth_rw 2 [hF]; rw [Finset.mul_sum, ← s]
    exact Finset.sum_congr rfl fun n _ => by nth_rw 1 [← u2 n]; rw [((cF.pow_left _).pow_left n).eq, mul_assoc F, mul_assoc F, ← pow_mul, k]
  have eA : A = (1 - (p : ℚ)⁻¹ • F) * (2 : ℚ)⁻¹ • (1 + i) := smul_right_injective R (mul_ne_zero two_ne_zero q0) <| by
    simp only
    rw [Algebra.smul_def, map_mul, map_natCast, map_ofNat, hA, mul_smul_comm, smul_smul, mul_right_comm, mul_inv_cancel₀ two_ne_zero, one_mul, ← smul_mul_assoc, smul_sub, smul_inv_smul₀ q0,
      Nat.cast_smul_eq_nsmul, nsmul_one]
  have c1 : ∀ y, Commute y F → Commute y (1 - (p : ℚ)⁻¹ • F) := fun y h => (Commute.one_right y).sub_right (h.smul_right _)
  have c2 : ∀ y, Commute y i → Commute y ((2 : ℚ)⁻¹ • (1 + i)) := fun y h => ((Commute.one_right y).add_right h).smul_right _
  have i1 : i * (1 + i) = 1 + i := by rw [mul_add, h2, mul_one, add_comm]
  have F0 : F * (1 - (p : ℚ)⁻¹ • F) = 0 := by rw [mul_sub, mul_smul_comm, FF, inv_smul_smul₀ q0, mul_one, sub_self]
  refine ⟨e1, e3, eA ▸ IsIdempotentElem.mul_of_commute (c2 _ (c1 _ ci).symm) ?_ ?_, by rw [eA, ← mul_assoc, (c1 _ ci).eq, mul_assoc, mul_smul_comm, i1], by rw [eA, ← mul_assoc, F0, zero_mul],
    eA ▸ (c1 _ (cF.add_left (cF.pow_left _))).mul_right (c2 _ ?_), eA ▸ mul_mem (sub_mem (one_mem _) (Subalgebra.smul_mem _ (Algebra.adjoin_mono (by simp) mF) _))
      (Subalgebra.smul_mem _ (add_mem (one_mem _) (Algebra.subset_adjoin (by simp))) _)⟩
  · rw [IsIdempotentElem, sub_mul, smul_mul_assoc, F0, smul_zero, one_mul, sub_zero]
  · rw [IsIdempotentElem, smul_mul_smul_comm, add_mul, i1, one_mul]
    module
  · rw [Commute, SemiconjBy, add_mul, mul_add, e4, e3, add_comm]
theorem nr_int {R : Type} [Ring R] [Algebra ℚ R] {s : Set R} {y : R} (h : y ∈ Algebra.adjoin ℚ s) : ∃ n : ℕ, n ≠ 0 ∧ n • y ∈ Subring.closure s := by
  induction h using Algebra.adjoin_induction with
  | mem y h => exact ⟨1, one_ne_zero, by simpa using Subring.subset_closure h⟩
  | algebraMap q => exact ⟨q.den, q.den_nz, by rw [← map_nsmul, nsmul_eq_mul, Rat.den_mul_eq_num, map_intCast]; exact intCast_mem _ _⟩
  | add y z _ _ a b =>
    obtain ⟨n, n0, a⟩ := a
    obtain ⟨k, k0, b⟩ := b
    exact ⟨n * k, mul_ne_zero n0 k0, by rw [smul_add, mul_smul n k z, mul_comm, mul_smul]; exact add_mem (nsmul_mem a _) (nsmul_mem b _)⟩
  | mul y z _ _ a b =>
    obtain ⟨n, n0, a⟩ := a
    obtain ⟨k, k0, b⟩ := b
    exact ⟨n * k, mul_ne_zero n0 k0, by rw [← smul_mul_smul_comm]; exact mul_mem a b⟩
theorem nr_emb {K C : Type} [Field K] [Field C] [IsAlgClosed C] {p m : ℕ} [Fact p.Prime] {θ : K} (h : IsPrimitiveRoot θ (p ^ (m + 1))) {E : Subfield K} {α : E} (e : α.1 = θ + θ⁻¹) (τ : E →+* C) :
    ∃ z, IsPrimitiveRoot z (p ^ (m + 1)) ∧ τ α = z + z⁻¹ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.C 1 * X ^ 2 + Polynomial.C (-τ α) * X + Polynomial.C 1) (by rw [degree_quadratic one_ne_zero]; simp)
  simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hz
  have z0 : z ≠ 0 := fun o => by simp [o] at hz
  have e' : τ α = z + z⁻¹ := by field_simp; linear_combination -hz
  have k : ∀ {L : Type} [Field L] (σ : E →+* L) (y : L), y ≠ 0 → σ α = y + y⁻¹ → ∀ n, (dickson 1 1 n).eval α = 2 ↔ y ^ n = 1 := fun σ y y0 o n => by
    rw [← σ.injective.eq_iff, ← eval₂_at_apply, ← eval_map, map_dickson, map_one, o, dickson_one_one_eval_add_inv _ _ (mul_inv_cancel₀ y0), map_ofNat, inv_pow]
    have := pow_ne_zero n y0
    refine ⟨fun q => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_), fun q => by rw [q]; norm_num⟩
    field_simp at q
    linear_combination q
  have q := fun n => (k τ z z0 e' n).symm.trans (k E.subtype θ (h.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) e n)
  exact ⟨z, ⟨(q _).2 h.pow_eq_one, fun n o => h.dvd_of_pow_eq_one n ((q n).1 o)⟩, e'⟩
section
variable {C M : Type} [Field C] [CharZero C] [AddCommGroup M] [Module C M]
omit [CharZero C] in
theorem nr_dim [IsAlgClosed C] [FiniteDimensional C M] {y : End C M} {f : C[X]} (sq : Squarefree f) (h : aeval y f = 0) {s : Finset C} (hs : ∀ μ, f.IsRoot μ → μ ∈ s) :
    finrank C M = ∑ μ ∈ s, finrank C (y.eigenspace μ) := by
  classical
  rw [Finset.sum_congr rfl fun μ _ => by rw [← (End.isSemisimple_of_squarefree_aeval_eq_zero sq h).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq, ← count_roots], Multiset.sum_count_eq_card fun μ o => hs μ ((End.isRoot_of_hasEigenvalue ((End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (isRoot_of_mem_roots o))).dvd (minpoly.dvd _ _ h)),
    IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
theorem nr_phi [Algebra ℚ (End C M)] {p m : ℕ} (pp : p.Prime) (p2 : p ≠ 2) {d i A : End C M} (h1 : d ^ p ^ (m + 1) = 1) (h2 : i * i = 1) (h3 : d * i * d = i)
    (hA : 2 * p * A = (p - ∑ k ∈ Finset.range p, (d ^ p ^ m) ^ k) * (1 + i)) {ζ : C} (z : IsPrimitiveRoot ζ (p ^ (m + 1))) {P : Submodule C M}
    (hP : ∀ v, v ∈ P ↔ A v = v ∧ (d + d ^ (p ^ (m + 1) - 1)) v = (ζ + ζ⁻¹) • v) : ∃ φ : d.eigenspace ζ ≃ₗ[C] P, ∀ v, (φ v).1 = v.1 + i v := by
  obtain ⟨e1, e2, -, e3, -⟩ := nr_ring pp.ne_zero h1 h2 h3 hA
  have e0 := (Commute.self_pow d _).eq.symm.trans e1
  generalize d ^ (p ^ (m + 1) - 1) = b at *
  have z0 := z.ne_zero (pow_ne_zero _ pp.ne_zero)
  have z1 : ζ - ζ⁻¹ ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 ((dvd_pow_self p m.succ_ne_zero).trans (z.dvd_of_pow_eq_one 2 (by
    rw [sq]; nth_rw 2 [sub_eq_zero.1 o]; exact mul_inv_cancel₀ z0))))
  have ii : ∀ v, i (i v) = v := LinearMap.congr_fun h2
  have k : ∀ ξ v, IsPrimitiveRoot ξ (p ^ (m + 1)) → d v = ξ • v → b v = ξ⁻¹ • v ∧ (∑ k ∈ Finset.range p, (d ^ p ^ m) ^ k) v = 0 := fun ξ v r o => by
    have := LinearMap.congr_fun e0 v
    rw [End.mul_apply, o, map_smul, End.one_apply] at this
    refine ⟨(eq_inv_smul_iff₀ (r.ne_zero (pow_ne_zero _ pp.ne_zero))).2 this, ?_⟩
    have := End.aeval_apply_of_mem_apply_eq_smul (p := cyclotomic (p ^ (m + 1)) C) o
    rw [r.isRoot_cyclotomic (pow_pos pp.pos _), cyclotomic_prime_pow_eq_geom_sum pp] at this
    simpa only [map_sum, map_pow, aeval_X, zero_smul] using this
  have l : ∀ v : d.eigenspace ζ, d v = ζ • v.1 ∧ d (i v) = ζ⁻¹ • i v := fun v => by
    have a := End.mem_eigenspace_iff.1 v.2
    have := LinearMap.congr_fun h3 v
    rw [End.mul_apply, a, map_smul, End.mul_apply] at this
    exact ⟨a, (eq_inv_smul_iff₀ z0).2 this⟩
  refine ⟨.ofBijective (((1 + i) ∘ₗ (d.eigenspace ζ).subtype).codRestrict P fun v => (hP _).2 ?_) ⟨(injective_iff_map_eq_zero _).2 fun v o => Subtype.ext ?_, fun u => ?_⟩, fun _ => rfl⟩
  · obtain ⟨a1, a2⟩ := k _ _ z (l v).1
    obtain ⟨a3, a4⟩ := k _ _ z.inv (l v).2
    change A (v.1 + i v) = v.1 + i v ∧ (d + b) (v.1 + i v) = _ • (v.1 + i v)
    refine ⟨smul_right_injective M (mul_ne_zero two_ne_zero (Nat.cast_ne_zero (R := C).2 pp.ne_zero)) ?_, ?_⟩
    · have := LinearMap.congr_fun hA (v.1 + i v)
      simp only [End.mul_apply, LinearMap.add_apply, End.one_apply, map_add i, ii, LinearMap.sub_apply, map_add (∑ k ∈ Finset.range p, (d ^ p ^ m) ^ k), a2, a4, End.natCast_apply, End.ofNat_apply,
        ← Nat.cast_smul_eq_nsmul C] at this
      linear_combination (norm := module) this
    · simp only [LinearMap.add_apply, map_add, l v, a1, a3, inv_inv]
      module
  · have a : v.1 + i v = 0 := congrArg Subtype.val o
    have := congrArg d a
    rw [map_add, (l v).1, (l v).2, map_zero] at this
    exact (smul_eq_zero_iff_right z1).1 (by linear_combination (norm := module) this - ζ⁻¹ • a)
  obtain ⟨a1, a2⟩ := (hP _).1 u.2
  have a3 := LinearMap.congr_fun e3 u
  rw [End.mul_apply, a1] at a3
  have a4 := LinearMap.congr_fun e2 u
  rw [End.mul_apply, End.mul_apply, a3] at a4
  rw [LinearMap.add_apply] at a2
  have a5 := congrArg d a2
  rw [map_add, map_smul, ← End.mul_apply d b, e1, End.one_apply] at a5
  have a6 : d (d u - ζ⁻¹ • u.1) = ζ • (d u - ζ⁻¹ • u.1) := by
    rw [map_sub, map_smul, smul_sub, smul_inv_smul₀ z0]
    linear_combination (norm := module) a5
  refine ⟨⟨(ζ - ζ⁻¹)⁻¹ • (d u - ζ⁻¹ • u.1), Submodule.smul_mem _ _ (End.mem_eigenspace_iff.2 a6)⟩, Subtype.ext (show (1 + i) ((ζ - ζ⁻¹)⁻¹ • (d u - ζ⁻¹ • u.1)) = u.1 from ?_)⟩
  rw [map_smul, inv_smul_eq_iff₀ z1, LinearMap.add_apply, End.one_apply, map_sub, map_smul, a3, a4]
  linear_combination (norm := module) a2
end
theorem nr_alg {k C : Type} [Field k] [CharZero k] [Field C] [CharZero C] [IsAlgClosed C] [Algebra k C] {p w m : ℕ} [Fact p.Prime] (p2 : p ≠ 2) {d i : End k (Fin w → k)}
    (h1 : d ^ p ^ (m + 1) = 1) (h2 : i * i = 1) (h3 : d * i * d = i) {θ : C} (hθ : IsPrimitiveRoot θ (p ^ (m + 1)))
    (rk : ∀ ζ, IsPrimitiveRoot ζ (p ^ (m + 1)) → finrank C (End.eigenspace (d.baseChange C) ζ) = 2) :
    ∃ (E : Subfield C) (a : E →ₙ+* End k (Fin w → k)) (φ : End.eigenspace (d.baseChange C) θ ≃ₗ[C] ↥(⨅ e, End.eigenspace ((a e).baseChange C) e.1)),
    (NumberField E ∧ finrank k (a 1).range = 2 * finrank ℚ E) ∧ (2 * p * a 1 = (p - ∑ j ∈ Finset.range p, (d ^ p ^ m) ^ j) * (1 + i) ∧ IsPrimitiveRoot θ (p ^ (m + 1)) ∧
      E = Subfield.closure {θ + θ⁻¹} ∧ ∀ e : E, e.1 = θ + θ⁻¹ → a e = (d + d ^ (p ^ (m + 1) - 1)) * a 1) ∧
      (∀ (f : E →+* ℂ) e, (f e).im = 0) ∧ (∀ e, a e ∈ Algebra.adjoin ℚ {d, i}) ∧ i * a 1 = a 1 ∧ ∀ v, (φ v).1 = v.1 + i.baseChange C v := by
  classical
  have pp : p.Prime := Fact.out
  have n0 := pow_pos pp.pos (m + 1)
  obtain ⟨A, hA⟩ : ∃ A : End k (Fin w → k), 2 * p * A = (p - ∑ j ∈ Finset.range p, (d ^ p ^ m) ^ j) * (1 + i) := ⟨(2 * p : ℚ)⁻¹ • _, by
    rw [← map_natCast (algebraMap ℚ _) p, ← map_ofNat (algebraMap ℚ _) 2, ← map_mul, ← Algebra.smul_def, smul_inv_smul₀ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 pp.ne_zero))]⟩
  obtain ⟨-, -, r1, r2, r3, r4, r5⟩ := nr_ring pp.ne_zero h1 h2 h3 hA
  obtain ⟨x, hx⟩ : ∃ x, x = d + d ^ (p ^ (m + 1) - 1) := ⟨_, rfl⟩
  let E := Subfield.closure {θ + θ⁻¹}
  let α : E := ⟨_, Subfield.subset_closure rfl⟩
  have al : IsIntegral ℚ (θ + θ⁻¹) := ((hθ.isIntegral n0).add (hθ.inv.isIntegral n0)).tower_top
  have le : E ≤ (IntermediateField.adjoin ℚ {θ + θ⁻¹}).toSubfield := Subfield.closure_le.2 (IntermediateField.subset_adjoin _ _)
  have := IntermediateField.adjoin.finiteDimensional al
  have : FiniteDimensional ℚ E := .of_injective (V₂ := IntermediateField.adjoin ℚ {θ + θ⁻¹}) (Subfield.inclusion le).toRatAlgHom.toLinearMap (Subfield.inclusion le).injective
  have : NumberField E := {}
  have ev : ∀ {L : Type} [Field L] [CharZero L] (τ : E →+* L) (f : ℚ[X]), τ (aeval α f) = aeval (τ α) f := fun τ f => (aeval_algHom_apply τ.toRatAlgHom α f).symm
  have : ∀ e : E, ∃ f : ℚ[X], aeval α f = e := fun e => by
    have := (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic al.isAlgebraic).le (le e.2)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this.imp fun f o => Subtype.ext ((ev E.subtype f).trans o)
  choose f hf using this
  have wd : ∀ g g' : ℚ[X], aeval α g = aeval α g' → aeval x g * A = aeval x g' * A := fun g g' o => by
    obtain ⟨q, hq⟩ : cyclotomic (p ^ (m + 1)) ℚ ∣ (g - g').comp (X + X ^ (p ^ (m + 1) - 1)) := by
      rw [cyclotomic_eq_minpoly_rat hθ n0]
      refine minpoly.dvd _ _ ?_
      rw [aeval_comp, map_add, map_pow, aeval_X, pow_sub₀ _ (hθ.ne_zero n0.ne') n0, hθ.pow_eq_one, one_mul, pow_one]
      exact (ev E.subtype _).symm.trans (by rw [map_sub, o, sub_self, map_zero])
    have := congrArg (aeval d) hq
    rw [aeval_comp, map_add, map_pow, aeval_X, ← hx, mul_comm, map_mul, cyclotomic_prime_pow_eq_geom_sum pp] at this
    simp only [map_sum, map_pow, aeval_X] at this
    rw [← sub_eq_zero, ← sub_mul, ← map_sub, this, mul_assoc, r3, mul_zero]
  have cm : ∀ g : ℚ[X], Commute A (aeval x g) := fun g => Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton _ _) (hx ▸ r4.symm)
  let a : E →ₙ+* End k (Fin w → k) :=
    { toFun := fun e => aeval x (f e) * A
      map_mul' := fun e e' => by rw [wd _ (f e * f e') (by simp [hf]), map_mul, mul_assoc, mul_assoc, ← mul_assoc A, (cm _).eq, mul_assoc, r1]
      map_zero' := by rw [wd _ 0 (by simp [hf]), map_zero, zero_mul]
      map_add' := fun e e' => by rw [wd _ (f e + f e') (by simp [hf]), map_add, add_mul] }
  have a1 : a 1 = A := (wd _ 1 (by simp [hf])).trans (by simp)
  have a2 : a α = x * A := (wd _ X (by simp [hf])).trans (by simp)
  let b := (End.baseChangeHom k C (Fin w → k)).toRingHom.toRatAlgHom
  have ph := fun ζ z P h => nr_phi pp p2 (d := b d) (i := b i) (A := b A) (by rw [← map_pow, h1, map_one]) (by rw [← map_mul, h2, map_one]) (by rw [← map_mul, ← map_mul, h3])
    (by simpa only [map_mul, map_sub, map_add, map_sum, map_pow, map_natCast, map_ofNat, map_one] using congrArg b hA) (ζ := ζ) z (P := P) h
  simp only [← map_pow, ← map_add, ← hx] at ph
  have bv : ∀ g : ℚ[X], b (aeval x g * A) = aeval (b x) (g.map (algebraMap ℚ C)) * b A := fun g => by rw [map_mul, aeval_map_algebraMap, aeval_algHom_apply]
  obtain ⟨φ, hφ⟩ := ph θ hθ (⨅ e, End.eigenspace ((a e).baseChange C) e.1) fun v => by
    simp only [Submodule.mem_iInf, End.mem_eigenspace_iff]
    refine ⟨fun h => ?_, fun h e => ?_⟩
    · have u : b A v = v := a1 ▸ (h 1).trans (one_smul _ _)
      have := h α
      rw [a2] at this
      exact ⟨u, by rw [← u, ← End.mul_apply, ← map_mul, u]; exact this⟩
    · refine (LinearMap.congr_fun (bv _) v).trans ?_
      rw [End.mul_apply, h.1, End.aeval_apply_of_mem_apply_eq_smul h.2, eval_map_algebraMap]
      exact congrArg (· • v) ((ev E.subtype _).symm.trans (congrArg _ (hf e)))
  refine ⟨E, a, φ, ⟨‹_›, ?_⟩, ⟨a1 ▸ hA, hθ, rfl, fun e o => by rw [show e = α from Subtype.ext o, a2, a1, hx]⟩, fun τ e => ?_, fun e => mul_mem (Algebra.adjoin_le ?_ (aeval_mem_adjoin_singleton _ _)) r5, a1 ▸ r2, hφ⟩
  · have id : IsIdempotentElem (b A) := by rw [IsIdempotentElem, ← map_mul, r1]
    have mp : ∀ v ∈ LinearMap.range (b A), b x v ∈ LinearMap.range (b A) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨b x v, by rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul, hx, r4.eq]⟩
    have e := nr_dim (y := (b x).restrict mp) (f := (minpoly ℚ α).map (algebraMap ℚ C)) (Separable.map (Algebra.IsSeparable.isSeparable ℚ α)).squarefree (LinearMap.ext fun ⟨_, v, rfl⟩ => Subtype.ext <| by
      have := LinearMap.congr_fun (bv (minpoly ℚ α)) v
      rw [wd _ 0 (by simp), map_zero, zero_mul, map_zero] at this
      rw [aeval_endomorphism, Polynomial.sum, Submodule.coe_sum]
      rw [End.mul_apply, aeval_endomorphism] at this
      simpa [Polynomial.sum, End.pow_restrict _ mp] using this.symm) (s := Finset.univ.image fun τ : E →+* C => τ α) fun μ o => by
      simpa using (NumberField.Embeddings.range_eval_eq_rootSet_minpoly E C α).ge ((mem_rootSet_of_ne (minpoly.ne_zero_of_finite _ _)).2 ((eval_map_algebraMap _ μ).symm.trans o))
    rw [Finset.sum_const_nat (m := 2) fun μ o => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 o
      obtain ⟨z, z1, z2⟩ := nr_emb hθ (α := α) rfl τ
      rw [← Submodule.finrank_map_subtype_eq, End.eigenspace, ← Submodule.inf_genEigenspace, ← rk z z1, z2]
      exact (ph z z1 _ fun v => and_congr (LinearMap.IsIdempotentElem.mem_range_iff id) End.mem_eigenspace_iff).choose.finrank_eq.symm,
      Finset.card_image_of_injective (f := fun τ : E →+* C => τ α) _ fun τ τ' (o : τ α = τ' α) => RingHom.ext fun e => by rw [← hf e, ev, ev, o], Finset.card_univ, NumberField.Embeddings.card, mul_comm] at e
    have t := LinearMap.trace_baseChange A C
    rw [(LinearMap.IsIdempotentElem.isProj_range _ r1).trace, map_natCast] at t
    rw [a1, ← e]
    exact_mod_cast t.symm.trans (LinearMap.IsIdempotentElem.isProj_range _ id).trace
  · obtain ⟨z, z1, z2⟩ := nr_emb hθ (α := α) rfl τ
    rw [← hf e, ev, z2, Complex.inv_eq_conj (z1.norm'_eq_one n0.ne'), Complex.add_conj, ← Complex.coe_algebraMap, aeval_algebraMap_apply]
    rfl
  · exact Set.singleton_subset_iff.2 (hx ▸ add_mem (Algebra.subset_adjoin (by simp)) (pow_mem (Algebra.subset_adjoin (by simp)) _))
end ProPGrothendieck.FourPuncturedLine.K
