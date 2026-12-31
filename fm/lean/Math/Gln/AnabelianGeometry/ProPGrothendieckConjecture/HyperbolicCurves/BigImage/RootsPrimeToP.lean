import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.BracketAlgebra

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Matrix Module Filter Topology
open scoped Kronecker
section
variable {Λ F K G m n : Type} [CommRing Λ] [IsDomain Λ] [Field F] [Algebra Λ F] [IsFractionRing Λ F] [Field K] [Fintype m] [Fintype n]
omit [IsDomain Λ] [Fintype m] [Fintype n] in
theorem matrix_map_smul_ringHom {R : Type} [CommRing R] (φ : Λ →+* R) (c : Λ) (b : Matrix m n Λ) : (c • b).map φ = φ c • b.map φ := by ext; simp
variable (F) in
omit [IsDomain Λ] in
theorem span_generic_eq_top_of_span_specialization_eq_top (φ : Λ →+* K) (v : G → Matrix m n Λ) (h : Submodule.span K (Set.range fun g => (v g).map φ) = ⊤) : Submodule.span F (Set.range fun g => (v g).map (algebraMap Λ F)) = ⊤ := by
  classical
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' K fun g => (v g).map φ
  let σ := (Basis.mk li (s.trans h).ge).indexEquiv (stdBasis K m n)
  let M : Matrix (m × n) (m × n) Λ := .of fun s t => v (a (σ.symm s)) t.1 t.2
  have d : M.det ≠ 0 := fun z => by
    have := (isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := φ.mapMatrix M)).1 ((li.comp _ σ.symm.injective).map' _ (LinearEquiv.curry K K m n).symm.ker))
    rw [← φ.map_det, z, map_zero] at this
    exact not_isUnit_zero this
  have := (linearIndependent_rows_of_det_ne_zero (A := (algebraMap Λ F).mapMatrix M) (by
    rw [← RingHom.map_det]; exact (map_ne_zero_iff _ (IsFractionRing.injective Λ F)).2 d)).map' _ (LinearEquiv.curry F F m n).ker
  have fd : FiniteDimensional F (Matrix m n F) := Module.Finite.of_basis (stdBasis F m n)
  have l : LinearIndependent F fun s => (v (a (σ.symm s))).map (algebraMap Λ F) := this
  refine eq_top_iff.2 ((l.span_eq_top_of_card_eq_finrank' (by simp [finrank_matrix])).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨s, rfl⟩
  exact ⟨_, rfl⟩
omit [Fintype m] [Fintype n] in
theorem exists_ne_zero_map_mem_span_specialization (v : G → Matrix m n Λ) (b : Matrix m n Λ) (h : b.map (algebraMap Λ F) ∈ Submodule.span F (Set.range fun g => (v g).map (algebraMap Λ F))) :
    ∃ δ ≠ 0, ∀ φ : Λ →+* K, φ δ ≠ 0 → b.map φ ∈ Submodule.span K (Set.range fun g => (v g).map φ) := by
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors Λ) F _ _ h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ht
  refine ⟨t, nonZeroDivisors.coe_ne_zero t, fun φ o => (Submodule.smul_mem_iff _ o).1 ?_⟩
  have : φ t • b.map φ = ∑ g ∈ c.support, φ (c g) • (v g).map φ := by
    ext i j
    have := congrFun (congrFun hc i) j
    simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Submonoid.smul_def, Algebra.smul_def, ← map_mul, ← map_sum, (IsFractionRing.injective Λ F).eq_iff] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_mul, ← map_sum, this]
  rw [this]
  exact sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
theorem exists_trace_mul_eq_mul_linearForm (h : Matrix m m F →ₗ[F] F) : ∃ s ≠ 0, ∃ c : Matrix m m Λ, ∀ M : Matrix m m Λ, algebraMap Λ F (trace (c * M)) = algebraMap Λ F s * h (M.map (algebraMap Λ F)) := by
  classical
  obtain ⟨s, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Λ) fun q : m × m => h (single q.2 q.1 1)
  choose c hc using k
  refine ⟨s, nonZeroDivisors.coe_ne_zero s, .of fun i j => c (i, j), fun M => ?_⟩
  rw [matrix_eq_sum_single (M.map _), Finset.sum_comm]
  simp only [trace, diag, Matrix.mul_apply, map_sum, map_mul, of_apply, hc, Finset.mul_sum, Algebra.smul_def, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_one (algebraMap Λ F (M j i)), ← smul_eq_mul (algebraMap Λ F (M j i)), ← smul_single, map_smul]
  simp [mul_comm, mul_left_comm]
theorem exists_trace_form_separating_off_hypersurface {r : ℕ} (o : Fin r) (v : G → Matrix _ _ Λ) (h : ∀ a, bracketKroneckerMap F r a ∈ Submodule.span F (Set.range fun g => (v g).map (algebraMap Λ F)) → a = a o o • 1) :
    ∃ δ ≠ 0, ∀ φ : Λ →+* K, φ δ ≠ 0 → ∀ i j, ∃ c : Matrix _ _ K, (∀ a, trace (c * bracketKroneckerMap K r a) = (a - a o o • 1) i j) ∧ ∀ g, trace (c * (v g).map φ) = 0 := by
  have inj := IsFractionRing.injective Λ F
  have : ∀ q : Fin r × Fin r, ∃ s ≠ 0, ∃ c : Matrix _ _ Λ, (∀ a, trace (c * bracketKroneckerMap Λ r a) = s * (a - a o o • 1) q.1 q.2) ∧ ∀ g, trace (c * v g) = 0 := fun ⟨i, j⟩ => by
    let A := Submodule.span F (Set.range fun g => (v g).map (algebraMap Λ F))
    obtain ⟨f, e⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (A.mkQ.comp (bracketKroneckerMap F r))).ge (show entryLinearMap F F i j - (1 : Matrix _ _ F) i j • entryLinearMap F F o o ∈ _ from
      (Submodule.mem_dualAnnihilator _).2 fun a m => by simpa [mul_comm, sub_eq_zero] using congrFun (congrFun (h a ((Submodule.Quotient.mk_eq_zero _).1 m)) i) j)
    obtain ⟨s, s0, c, k⟩ := exists_trace_mul_eq_mul_linearForm (Λ := Λ) (f.comp A.mkQ)
    refine ⟨s, s0, c, fun a => inj ?_, fun g => inj ?_⟩
    · rw [k, bracketKroneckerMap_map, show (f.comp A.mkQ) (bracketKroneckerMap F r _) = _ from DFunLike.congr_fun e _]
      by_cases e : i = j <;> simp [e, Matrix.one_apply]
    · rw [k, LinearMap.comp_apply, show A.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨g, rfl⟩)]
      simp
  choose s s0 c c1 c2 using this
  refine ⟨∏ q, s q, Finset.prod_ne_zero_iff.2 fun q _ => s0 q, fun φ n i j => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at n
  have t : ∀ M, trace (((φ (s (i, j)))⁻¹ • (c (i, j)).map φ) * M.map φ) = (φ (s (i, j)))⁻¹ * φ (trace (c (i, j) * M)) := fun M => by
    rw [smul_mul_assoc, trace_smul, ← Matrix.map_mul, AddMonoidHom.map_trace, smul_eq_mul]
  refine ⟨(φ (s (i, j)))⁻¹ • (c (i, j)).map φ, fun a => ?_, fun g => by rw [t, c2, map_zero, mul_zero]⟩
  induction a using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b u w => rw [map_add, mul_add, trace_add, u, w]; simp; ring
  | h_std_basis k l x =>
    rw [show single k l x = x • (single k l 1).map φ by simp, map_smul, mul_smul_comm, trace_smul, ← bracketKroneckerMap_map, t, c1, map_mul, inv_mul_cancel_left₀ (n _ (Finset.mem_univ _))]
    by_cases e : k = o ∧ l = o <;> simp [Matrix.one_apply, single_apply, apply_ite φ, mul_sub, e]
end
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {r : ℕ}
theorem exists_nhds_one_scalar_of_trace_eq_zero (o : Fin r) (c : Fin r → Fin r → Matrix (Fin r × Fin r) (Fin r × Fin r) K) (h : ∀ i j a, trace (c i j * bracketKroneckerMap K r a) = (a - a o o • 1) i j) (z : ∀ i j, trace (c i j) = 0) :
    ∃ U, IsOpen U ∧ 1 ∈ U ∧ ∀ b ∈ U, (∀ i j, trace (c i j * beA b) = 0) → b = b o o • 1 := by
  let T : Matrix (Fin r) (Fin r) K → Matrix (Fin r) (Fin r) K →ₗ[K] Fin r → Fin r → K := fun y =>
    { toFun := fun a i j => trace (c i j * (a ⊗ₖ yᵀ - 1 ⊗ₖ (a * y)ᵀ)) + a o o * (1 : Matrix _ _ K) i j
      map_add' := fun a b => by ext; simp [add_mul, add_kronecker, kronecker_add, mul_sub, mul_add]; ring
      map_smul' := fun a b => by ext; simp [smul_kronecker, kronecker_smul, mul_sub, mul_add, mul_assoc] }
  refine ⟨{b | LinearIndependent K (T b.adjugate ∘ stdBasis K _ _)}, isOpen_setOf_linearIndependent.preimage (f := fun b => T (adjugate b) ∘ stdBasis K _ _) ?_, ?_, fun b m k => ?_⟩
  · refine continuous_pi fun q => continuous_pi fun i => continuous_pi fun j => ?_
    have := continuous_id.matrix_adjugate (X := Matrix (Fin r) (Fin r) K)
    refine (continuous_const.matrix_mul (.sub (continuous_matrix fun s t => continuous_const.mul (this.matrix_elem _ _)) (continuous_matrix fun s t =>
      continuous_const.mul ((continuous_const.matrix_mul this).matrix_elem _ _)))).matrix_trace.add continuous_const
  · refine (stdBasis K _ _).linearIndependent.map' _ (LinearMap.ker_eq_bot'.2 fun a e => Matrix.ext fun i j => ?_)
    simpa [T, ← bracketKroneckerMap_apply, h] using congrFun (congrFun e i) j
  · refine sub_eq_zero.1 ((injective_iff_map_eq_zero _).1 (LinearMap.injective_of_linearIndependent (stdBasis K _ _).span_eq m) _ (funext₂ fun i j => ?_))
    have : (b - b o o • 1) ⊗ₖ b.adjugateᵀ - 1 ⊗ₖ ((b - b o o • 1) * b.adjugate)ᵀ = beA b - b.det • (1 ⊗ₖ 1) := by
      rw [sub_mul, mul_adjugate]
      ext; simp only [beA, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, transpose_sub, transpose_smul, transpose_one, smul_mul_assoc, one_mul, smul_eq_mul]; ring
    show trace (c i j * _) + _ = _
    rw [this]
    simp [mul_sub, k, z]
theorem scalar_of_pow_scalar_of_coprime_of_tendsto {p m : ℕ} (h : p.Coprime m) (m0 : m ≠ 0) {b : Matrix (Fin r) (Fin r) K} {c : K} (e : b ^ m = c • 1) (t : Tendsto (fun j => b ^ p ^ j) atTop (𝓝 1)) : ∃ a : K, b = a • 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · exact ⟨c, by simpa [Nat.coprime_zero_left _ |>.1 h] using e⟩
  have : 1 ∈ Submodule.span K {b} := (Submodule.span K {b}).closed_of_finiteDimensional.mem_of_tendsto
    (t.comp (tendsto_id.const_mul_atTop' (Nat.totient_pos.2 (Nat.pos_of_ne_zero m0)))) (.of_forall fun j => by
      have := (Nat.ModEq.pow_totient h).pow j
      rw [one_pow, ← pow_mul] at this
      obtain ⟨k, f⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ p0)).1 this.symm
      refine Submodule.mem_span_singleton.2 ⟨c ^ k, ?_⟩
      rw [Function.comp, id, Nat.eq_add_of_sub_eq (Nat.one_le_pow _ _ p0) f, pow_succ, pow_mul, e, smul_pow, one_pow, smul_mul_assoc, one_mul])
  obtain ⟨a, f⟩ := Submodule.mem_span_singleton.1 this
  by_cases z : a = 0
  · exact ⟨0, by rw [← mul_one b, ← f, z]; simp⟩
  · exact ⟨a⁻¹, by rw [← f, inv_smul_smul₀ z]⟩
end ProPGrothendieck.HyperbolicCurves
