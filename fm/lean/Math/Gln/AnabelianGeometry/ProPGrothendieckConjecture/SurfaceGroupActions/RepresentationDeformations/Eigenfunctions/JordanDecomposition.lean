import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck Matrix Polynomial
open scoped Kronecker
section
variable {K n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n] {Θ θ : Matrix n n K}
omit [CharZero K] in
theorem mul_pow_eq_of_commutator_eq_self (h : Θ * θ = θ * Θ + θ) (m : ℕ) : Θ * θ ^ m = θ ^ m * Θ + (m : K) • θ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, h, Nat.cast_succ, add_smul, one_smul, smul_mul_assoc, mul_add, mul_assoc]
    abel
theorem pow_card_eq_zero_of_commutator_eq_self (h : Θ * θ = θ * Θ + θ) : θ ^ Fintype.card n = 0 := by
  have nil : IsNilpotent θ := by
    by_contra hn
    let f : Module.End K (Matrix n n K) := LinearMap.mulLeft K Θ - LinearMap.mulRight K Θ
    refine Set.infinite_range_of_injective (Nat.cast_injective (R := K)) (f.finite_hasEigenvalue.subset ?_)
    rintro _ ⟨m, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := θ ^ m) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun e => hn ⟨m, e⟩⟩
    simp [f, mul_pow_eq_of_commutator_eq_self h]
  have e := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent nil).eq_zero
  have c := Matrix.aeval_self_charpoly θ
  rw [sub_eq_zero.1 e] at c
  simpa using c
theorem exists_conj_add_of_commutator_eq_self (h : Θ * θ = θ * Θ + θ) : ∃ u : GL n K, (Θ + θ) * u = u * Θ ∧ ∀ a, Commute a θ → Commute a u := by
  have h' : Θ * (-θ) = (-θ) * Θ + (-θ) := by rw [mul_neg, h, neg_mul]; abel
  set η := -θ with hη
  let S : ℕ → Matrix n n K := fun N => ∑ i ∈ Finset.range N, ((i.factorial : K)⁻¹) • η ^ i
  have z := pow_card_eq_zero_of_commutator_eq_self h'
  generalize Fintype.card n = d at z
  have hS : ∀ N, Θ * S (N + 1) = S (N + 1) * Θ + η * S N := by
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih =>
      have a : S (N + 1 + 1) = S (N + 1) + (((N + 1).factorial : K)⁻¹) • η ^ (N + 1) := Finset.sum_range_succ _ _
      have b : S (N + 1) = S N + ((N.factorial : K)⁻¹) • η ^ N := Finset.sum_range_succ _ _
      have c : (((N + 1).factorial : K)⁻¹) * ((N + 1 : ℕ) : K) = (N.factorial : K)⁻¹ := by
        have : ((N + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 N.succ_ne_zero
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
      rw [a, mul_add, ih, mul_smul_comm, mul_pow_eq_of_commutator_eq_self h', smul_add, smul_smul, c, add_mul, smul_mul_assoc]
      conv_rhs => rw [show η * S (N + 1) = η * S N + ((N.factorial : K)⁻¹) • η ^ (N + 1) by rw [b, mul_add, mul_smul_comm, pow_succ']]
      abel
  have e : S (d + 1) = S d := by
    have b : S (d + 1) = S d + ((d.factorial : K)⁻¹) • η ^ d := Finset.sum_range_succ _ _
    rw [b, z, smul_zero, add_zero]
  have un : IsUnit (S (d + 1)) := by
    have b : S (d + 1) = _ := Finset.sum_range_succ' _ _
    rw [b]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    refine IsNilpotent.isUnit_add_one (Commute.isNilpotent_sum (fun i _ => IsNilpotent.smul (IsNilpotent.pow_succ _ ⟨d, z⟩) _) fun i j _ _ => ?_)
    exact ((Commute.pow_pow_self η _ _).smul_left _).smul_right _
  refine ⟨un.unit, ?_, fun a ha => ?_⟩
  · rw [IsUnit.unit_spec, add_mul, hS, ← e, hη, neg_mul]; abel
  · rw [IsUnit.unit_spec]
    exact Commute.sum_right _ _ _ fun i _ => (ha.neg_right.pow_right i).smul_right _
end
section
variable {K n m : Type} [Field K] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
theorem mul_aeval_eq_aeval_mul_of_semiconj {a : Matrix m m K} {b : Matrix n n K} {u : Matrix m n K} (h : u * b = a * u) (g : K[X]) : u * aeval b g = aeval a g * u := by
  induction g using Polynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one]
  | add f g x y => simp only [map_add, Matrix.mul_add, Matrix.add_mul, x, y]
  | monomial k c x => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), aeval_X, aeval_X, ← Matrix.mul_assoc, x, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
def IsGeneralizedEigenvector (T : Matrix n n K) (z : K) (v : n → K) : Prop := ∃ k : ℕ, aeval T ((X - C z) ^ k) *ᵥ v = 0
theorem generalizedEigenvector_iff_mem_maxGenEigenspace {T : Matrix n n K} {z v} : IsGeneralizedEigenvector T z v ↔ v ∈ Module.End.maxGenEigenspace (toLin' T) z := by
  rw [Module.End.mem_maxGenEigenspace]
  refine exists_congr fun k => ?_
  rw [← toLin'_apply, map_pow, toLin'_pow, map_sub, aeval_X, aeval_C, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, toLin'_one]; rfl
theorem IsGeneralizedEigenvector.map {T : Matrix n n K} {T' : Matrix m m K} {A : Matrix m n K} (h : A * T = T' * A) {z v} (g : IsGeneralizedEigenvector T z v) : IsGeneralizedEigenvector T' z (A *ᵥ v) :=
  g.imp fun k e => by rw [mulVec_mulVec, ← mul_aeval_eq_aeval_mul_of_semiconj h, ← mulVec_mulVec, e, mulVec_zero]
theorem IsGeneralizedEigenvector.shift {T θ : Matrix n n K} (h : T * θ = θ * T + θ) {z v} (g : IsGeneralizedEigenvector T z v) : IsGeneralizedEigenvector T (z + 1) (θ *ᵥ v) :=
  IsGeneralizedEigenvector.map (T := T + 1) (by rw [h, mul_add, mul_one]) (g.imp fun k e => by rw [← e]; simp)
omit [Fintype m] [DecidableEq m] in
theorem matrix_ext_of_generalizedEigenvectors [IsAlgClosed K] (T : Matrix n n K) {A B : Matrix m n K} (h : ∀ z v, IsGeneralizedEigenvector T z v → A *ᵥ v = B *ᵥ v) : A = B := by
  refine toLin'.injective (LinearMap.ext fun v => ?_)
  have : v ∈ ⨆ z, Module.End.maxGenEigenspace (toLin' T) z := by rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  exact (iSup_le fun z v g => h z v (generalizedEigenvector_iff_mem_maxGenEigenspace.2 g) : _ ≤ LinearMap.eqLocus (toLin' A) (toLin' B)) this
def IsFunctionalCalculus (h : K → K) (T S : Matrix n n K) : Prop := ∀ z v, IsGeneralizedEigenvector T z v → S *ᵥ v = h z • v
theorem IsFunctionalCalculus.nat [IsAlgClosed K] {h} {T S : Matrix n n K} {T' S' : Matrix m m K} {A : Matrix m n K} (a : IsFunctionalCalculus h T S) (b : IsFunctionalCalculus h T' S') (e : A * T = T' * A) : A * S = S' * A :=
  matrix_ext_of_generalizedEigenvectors T fun z v g => by rw [← mulVec_mulVec, ← mulVec_mulVec, a z v g, b z _ (g.map e), mulVec_smul]
theorem exists_polynomial_isFunctionalCalculus (h : K → K) {q : K[X]} (q0 : q ≠ 0) : ∃ f : K[X], (∀ z, q.IsRoot z → f.eval z = h z) ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] (T : Matrix n n K), aeval T q = 0 → IsFunctionalCalculus h T (aeval T f) := by
  classical
  obtain ⟨f, e⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun z : q.roots.toFinset => Ideal.span {(X - C z.1) ^ q.rootMultiplicity z.1})
    (fun i j u => (Ideal.isCoprime_span_singleton_iff _ _).2 (pairwise_coprime_X_sub_C Subtype.val_injective u).pow) fun z => C (h z)
  have d : ∀ z, (X - C z) ^ q.rootMultiplicity z ∣ f - C (h z) := fun z => by
    by_cases r : q.IsRoot z
    · exact Ideal.mem_span_singleton.1 (e ⟨z, by simpa [q0] using r⟩)
    · simp [rootMultiplicity_eq_zero r]
  refine ⟨f, fun z r => ?_, fun n _ _ T t z v ⟨k, g⟩ => ?_⟩
  · simpa [sub_eq_zero] using dvd_iff_isRoot.1 ((dvd_pow_self _ ((rootMultiplicity_pos q0).2 r).ne').trans (d z))
  obtain ⟨c, e⟩ := d z
  obtain ⟨r, w, o⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q q0 z
  obtain ⟨a, b, u⟩ := ((irreducible_X_sub_C z).coprime_iff_not_dvd.2 o).pow_left (m := k)
  have : f = C (h z) + (c * b * q + (f - C (h z)) * a * (X - C z) ^ k) := by
    generalize (X - C z) ^ q.rootMultiplicity z = y at *
    linear_combination (-(f - C (h z))) * u + b * r * e - c * b * w
  rw [this, map_add, map_add, map_mul _ _ q, map_mul _ _ (_ ^ _), t, mul_zero, zero_add, add_mulVec, ← mulVec_mulVec, g, mulVec_zero, add_zero, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mulVec, one_mulVec]
def IsJordanNilpotentPart (T N : Matrix n n K) : Prop := IsNilpotent N ∧ Commute T N ∧ Module.End.IsSemisimple (toLin' (T - N))
theorem IsJordanNilpotentPart.fc {T N : Matrix n n K} (h : IsJordanNilpotentPart T N) : IsFunctionalCalculus id T (T - N) := fun z v g =>
  Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil (generalizedEigenvector_iff_mem_maxGenEigenspace.1 g) (((Commute.refl T).sub_right h.2.1).map toLinAlgEquiv') h.2.2.isFinitelySemisimple
    (by show IsNilpotent (toLinAlgEquiv' T - toLinAlgEquiv' (T - N)); rw [← map_sub, sub_sub_cancel]; exact h.1.map toLinAlgEquiv')
theorem IsJordanNilpotentPart.nat [IsAlgClosed K] {T N : Matrix n n K} {T' N' : Matrix m m K} {A : Matrix m n K} (a : IsJordanNilpotentPart T N) (b : IsJordanNilpotentPart T' N') (e : A * T = T' * A) : A * N = N' * A := by
  have := a.fc.nat b.fc e
  rwa [Matrix.mul_sub, Matrix.sub_mul, e, sub_right_inj] at this
theorem IsJordanNilpotentPart.map {T N : Matrix n n K} (h : IsJordanNilpotentPart T N) (φ : Matrix n n K →ₐ[K] Matrix m m K) : IsJordanNilpotentPart (φ T) (φ N) := ⟨h.1.map φ, h.2.1.map φ,
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.2.2.minpoly_squarefree (by
    rw [← map_sub, minpoly_toLin', show toLin' (φ (T - N)) = toLinAlgEquiv' (φ (T - N)) from rfl, aeval_algHom_apply, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero])⟩
theorem exists_jordan_decomposition [PerfectField K] (T : Matrix n n K) : ∃ N, IsJordanNilpotentPart T N := by
  obtain ⟨a, u, s, -, x, y, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLin' T)
  obtain ⟨a, rfl⟩ := toLinAlgEquiv'.surjective a
  refine ⟨a, by simpa using x.map toLinAlgEquiv'.symm, toLinAlgEquiv'.injective ?_, ?_⟩
  · rw [map_mul, map_mul]; exact (Algebra.commute_of_mem_adjoin_self u).eq
  · rw [map_sub, e]; exact (add_sub_cancel_left _ s).symm ▸ y
theorem IsJordanNilpotentPart.jordanNilpotentPart_kronecker_sum [PerfectField K] {T N : Matrix n n K} {T' N' : Matrix m m K} (a : IsJordanNilpotentPart T N) (b : IsJordanNilpotentPart T' N') : IsJordanNilpotentPart (T ⊗ₖ 1 + 1 ⊗ₖ T') (N ⊗ₖ 1 + 1 ⊗ₖ N') := by
  have a' : IsJordanNilpotentPart (T ⊗ₖ (1 : Matrix m m K)) (N ⊗ₖ 1) := a.map ((kroneckerAlgEquiv n m K).toAlgHom.comp Algebra.TensorProduct.includeLeft)
  have b' : IsJordanNilpotentPart ((1 : Matrix n n K) ⊗ₖ T') (1 ⊗ₖ N') := b.map ((kroneckerAlgEquiv n m K).toAlgHom.comp Algebra.TensorProduct.includeRight)
  have c : ∀ (x : Matrix n n K) (y : Matrix m m K), Commute (x ⊗ₖ (1 : Matrix m m K)) (1 ⊗ₖ y) := fun x y => by simp [Commute, SemiconjBy, ← mul_kronecker_mul]
  refine ⟨(c _ _).isNilpotent_add a'.1 b'.1, (a'.2.1.add_right (c _ _)).add_left ((c _ _).symm.add_right b'.2.1), ?_⟩
  rw [add_sub_add_comm, map_add]
  exact .add_of_commute (((((c _ _).sub_right (c _ _)).sub_left ((c _ _).sub_right (c _ _)))).map toLinAlgEquiv') a'.2.2 b'.2.2
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem bc_inv_mul_bc {Γ : Type} [Group Γ] (ρ : Γ →* Matrix ι ι ℚ_[p]) (e : Γ) : bc (ρ e⁻¹) * bc (ρ e) = 1 := by
  rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
theorem trace_conj_aeval_eq_of_rigid {Θ : Fam p X.E} (r : IsRigidFamily₂ Θ) {ρ : X.E →* Matrix ι ι ℚ_[p]} (h : IsOuterRepresentation ρ) (g : ℂ_[p][X]) (B : Matrix ι ι ℂ_[p])
    (b : (∃ q, B = bc (ρ (X.j q))) ∨ ∀ T θ : Matrix ι ι ℂ_[p], T.charpoly = (Θ ι ρ).charpoly → T * θ = θ * T + θ → Commute (aeval T g) θ) {e} (m : e ∈ X.G) :
    (B * (bc (ρ e) * aeval (Θ ι ρ) g * bc (ρ e⁻¹))).trace = (B * aeval (Θ ι ρ) g).trace := by
  have v : ∀ T : Matrix ι ι ℂ_[p], MvPolynomial.eval (fun x => T x.1 x.2) (B.map MvPolynomial.C * aeval (mvPolynomialX ι ι ℂ_[p]) g).trace = (B * aeval T g).trace := fun T => by
    have := aeval_algHom_apply (MvPolynomial.aeval (R := ℂ_[p]) fun x : ι × ι => T x.1 x.2).mapMatrix (mvPolynomialX ι ι ℂ_[p]) g
    rw [mvPolynomialX_mapMatrix_aeval] at this
    rw [this]
    simp [trace, mul_apply]
  have := r ι ρ _ h (fun T θ c k s => by
    rw [v, v]
    obtain ⟨u, w, z⟩ := exists_conj_add_of_commutator_eq_self s
    rw [← (Units.mul_inv_eq_iff_eq_mul u).2 (mul_aeval_eq_aeval_mul_of_semiconj w.symm g)]
    rcases b with ⟨q, rfl⟩ | b
    · rw [← mul_assoc, ← mul_assoc, (z _ (k (ρ (X.j q)) ⟨q, rfl⟩).2).eq, trace_mul_comm, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    · rw [← (z _ (b T θ c s)).eq, Units.mul_inv_cancel_right]) e m
  rw [v, v] at this
  rw [← this, mul_aeval_eq_aeval_mul_of_semiconj (a := bc (ρ e) * Θ ι ρ * bc (ρ e⁻¹)) (by rw [mul_assoc _ _ (bc (ρ e)), bc_inv_mul_bc, mul_one]), mul_assoc _ (bc (ρ e)), mul_eq_one_comm.1 (bc_inv_mul_bc ρ e), mul_one]
theorem commute_rep_aeval_of_rigid {Θ : Fam p X.E} (r : IsRigidFamily₂ Θ) {ρ : X.E →* Matrix ι ι ℚ_[p]} (h : IsOuterRepresentation ρ) (g : ℂ_[p][X])
    (b : ∀ T θ : Matrix ι ι ℂ_[p], T.charpoly = (Θ ι ρ).charpoly → T * θ = θ * T + θ → Commute (aeval T g) θ) {e} (m : e ∈ X.G) : Commute (bc (ρ e)) (aeval (Θ ι ρ) g) := by
  have : bc (ρ e) * aeval (Θ ι ρ) g * bc (ρ e⁻¹) = aeval (Θ ι ρ) g := Matrix.ext fun i j => by simpa [trace_single_mul] using trace_conj_aeval_eq_of_rigid r h g (single j i 1) (.inr b) m
  show _ = _
  conv_rhs => rw [← this, mul_assoc, bc_inv_mul_bc, mul_one]
end ProPGrothendieck.SurfaceGroupOuterActions.C
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck Matrix Polynomial C
theorem jordanDecomposition_holds : FamilyJordanDecomposition := fun p _ X Θ nt => by
  choose ν h using fun (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]) => exists_jordan_decomposition (Θ ι ρ)
  refine ⟨ν, h, ⟨fun ρ _ => ?_, fun ι κ _ _ _ _ ρ ρ' c c' => ⟨fun A e => (h ι ρ).nat (h κ ρ') ((nt.2 ι κ ρ ρ' c c').1 A e), fun r e => ?_⟩⟩, fun r ι _ _ ρ a e m => ?_⟩
  · simpa [trace] using (isNilpotent_trace_of_isNilpotent (h _ ρ).1).eq_zero
  · simpa using (h _ r).nat ((h ι ρ).jordanNilpotentPart_kronecker_sum (h κ ρ')) (A := 1) (by rw [(nt.2 ι κ ρ ρ' c c').2 r e, one_mul, mul_one])
  obtain ⟨f, -, w⟩ := exists_polynomial_isFunctionalCalculus id (Θ ι ρ).charpoly_monic.ne_zero
  have := commute_rep_aeval_of_rigid r a (Polynomial.X - f) (fun T θ c s => matrix_ext_of_generalizedEigenvectors T fun z v g => ?_) m
  · rwa [map_sub, aeval_X, show aeval (Θ ι ρ) f = Θ ι ρ - ν ι ρ by simpa using (w _ _ (aeval_self_charpoly _)).nat (h ι ρ).fc (A := 1) (by simp), sub_sub_cancel] at this
  have u := w _ T (c ▸ aeval_self_charpoly T)
  rw [map_sub, aeval_X, sub_mul, mul_sub, s, sub_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec _ (aeval T f), u _ _ (g.shift s), ← mulVec_mulVec _ _ (aeval T f), u _ _ g, mulVec_smul]
  simp [add_smul]
end ProPGrothendieck.SurfaceGroupOuterActions
