import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.TranscendenceDegree

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem eval2_mul_of_isHomogeneous₂ {R F : Type*} [CommSemiring R] [CommSemiring F] (κ : R →+* F) {n m : ℕ}
    {φ : MvPolynomial (Fin n) R} (hφ : φ.IsHomogeneous m) (r : F) (c : Fin n → F) :
    eval₂ κ (fun i => r * c i) φ = r ^ m * eval₂ κ c φ := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hφ.degree_eq_sum_deg_support hs
  have h2 : ∑ i ∈ s.support, s i = ∑ i, s i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  rw [← h2, ← h1]
  ring

theorem homog_eval {k F : Type*} [Field k] [Field F] (κ : k →+* F) {n : ℕ}
    (P : MvPolynomial (Fin n) k) (j : Fin n) (c : Fin n → F) (hc : c j ≠ 0) :
    eval₂ κ c (∑ m ∈ Finset.range (P.totalDegree + 1),
      X j ^ (P.totalDegree - m) * homogeneousComponent m P) =
      c j ^ P.totalDegree * eval₂ κ (fun i => c i / c j) P := by
  obtain ⟨N, hN⟩ : ∃ N, N = P.totalDegree := ⟨_, rfl⟩
  rw [← hN]
  conv_rhs => rw [← sum_homogeneousComponent P]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum, ← hN]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmN : N - m + m = N := by
    have := Finset.mem_range.mp hm
    omega
  simp_rw [div_eq_inv_mul]
  rw [eval2_mul_of_isHomogeneous₂ κ (homogeneousComponent_isHomogeneous m P), eval₂_mul, eval₂_pow,
    eval₂_X]
  conv_rhs => rw [← hmN, pow_add]
  rw [inv_pow]
  field_simp

theorem eval2_div_eq_zero_of_homogeneous_vanishing {k L Ω : Type*} [Field k] [Field L] [Field Ω] (κL : k →+* L) (κΩ : k →+* Ω)
    {n : ℕ} (a : Fin n → L) (Q : Fin n → Ω) (j : Fin n) (ha : a j ≠ 0) (hQ : Q j ≠ 0)
    (hY : ∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m →
      eval₂ κL a P = 0 → eval₂ κΩ Q P = 0)
    (P : MvPolynomial (Fin n) k) (hP : eval₂ κL (fun i => a i / a j) P = 0) :
    eval₂ κΩ (fun i => Q i / Q j) P = 0 := by
  classical
  set N := P.totalDegree
  set H : MvPolynomial (Fin n) k :=
    ∑ m ∈ Finset.range (N + 1), X j ^ (N - m) * homogeneousComponent m P with hH
  have hHom : H.IsHomogeneous N := by
    refine IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hmN : N - m + m = N := by
      have := Finset.mem_range.mp hm
      omega
    have := (isHomogeneous_X_pow (R := k) j (N - m)).mul
      (homogeneousComponent_isHomogeneous m P)
    rwa [hmN] at this
  have h1 : eval₂ κL a H = 0 := by rw [hH, homog_eval κL P j a ha, hP, mul_zero]
  have h2 := hY N H hHom h1
  rw [hH, homog_eval κΩ P j Q hQ] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hQ)

theorem q_trans {Ω : Type} [Field Ω] [Algebra HH Ω] (q : Fin (d + 1) → Ω) (j : Fin (d + 1))
    (hqj : q j = 1) (hθ : ∑ i, algebraMap HH Ω (extensionVar K d HH i) * q i = 0) :
    ∃ i, ∀ p : Polynomial K, p ≠ 0 →
      p.eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) (q i) ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  set κ' := (algebraMap HH Ω).comp (extensionConstHom K d HH) with hκ'
  letI : Algebra K Ω := κ'.toAlgebra
  have hint : ∀ i, IsIntegral K (q i) := by
    intro i
    obtain ⟨p, hp, hp0⟩ := hcon i
    exact IsAlgebraic.isIntegral ⟨p, hp, by rw [Polynomial.aeval_def]; exact hp0⟩
  obtain ⟨E, hE⟩ : ∃ E, E = IntermediateField.adjoin K (Set.range q) := ⟨_, rfl⟩
  haveI : FiniteDimensional K E := hE ▸
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
  have hqE : ∀ i, q i ∈ E := fun i => hE ▸ IntermediateField.subset_adjoin K (Set.range q) ⟨i, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Module.finrank K E := ⟨_, rfl⟩
  let b : Module.Basis (Fin r) K E := (Module.finBasis K E).reindex (finCongr hr.symm)
  let qE : Fin (d + 1) → E := fun i => ⟨q i, hqE i⟩
  let Mi : Fin (d + 1) → Matrix (Fin r) (Fin r) K := fun i => Algebra.leftMulMatrix b (qE i)
  let N : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (d + 1)) K) := ∑ i, (X i : MvPolynomial (Fin (d + 1)) K) •
    (Mi i).map (C : K →+* MvPolynomial (Fin (d + 1)) K)
  have hentry : ∀ s t, N s t = ∑ i, X i * C (Mi i s t) := by
    intro s t
    simp [N, Matrix.sum_apply]
  have hkey : ∀ i s, ∑ t, κ' (Mi i t s) * (b t : Ω) = q i * (b s : Ω) := by
    intro i s
    have h1 := congrArg E.val (b.sum_repr (qE i * b s))
    have h2 : E.val (qE i * b s) = q i * (b s : Ω) := map_mul E.val _ _
    rw [map_sum, h2] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, Algebra.smul_def]
    simp [Mi, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, RingHom.algebraMap_toAlgebra]
  have hP0 : N.det ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun i => if i = j then (1 : K) else 0)) h0
    rw [RingHom.map_det, map_zero] at h1
    have h2 : (MvPolynomial.eval (fun i => if i = j then (1 : K) else 0)).mapMatrix N = 1 := by
      have hq1 : qE j = 1 := Subtype.ext hqj
      have h3 : Mi j = 1 := by simp only [Mi, hq1, map_one]
      ext s t
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hentry, map_sum, ← h3]
      simp
    rw [h2, Matrix.det_one] at h1
    exact one_ne_zero h1
  apply hP0
  apply θ_indep (K := K) (d := d) (HH := HH) (Ω := Ω)
  rw [← coe_eval₂Hom, RingHom.map_det, ← Matrix.exists_vecMul_eq_zero_iff]
  have hr0 : 0 < r := hr ▸ Module.finrank_pos
  refine ⟨fun s => (b s : Ω), ?_, ?_⟩
  · intro hv
    have := congrFun hv ⟨0, hr0⟩
    exact b.ne_zero ⟨0, hr0⟩ (Subtype.ext this)
  · funext s
    rw [Pi.zero_apply]
    show ∑ t, (b t : Ω) * eval₂Hom κ' (fun j => algebraMap HH Ω (extensionVar K d HH j)) (N t s) = 0
    simp only [hentry, map_sum, map_mul, coe_eval₂Hom, eval₂_X, eval₂_C]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h4 : ∀ i, ∑ t, (b t : Ω) * (algebraMap HH Ω (extensionVar K d HH i) * κ' (Mi i t s)) =
        algebraMap HH Ω (extensionVar K d HH i) * q i * (b s : Ω) := by
      intro i
      rw [mul_assoc, ← hkey i s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.sum_mul, hθ, zero_mul]

theorem eval2_eq_zero_of_transcendental_specialisation {k L Ω : Type*} [Field k] [Field L] [Field Ω] (κL : k →+* L) (κΩ : k →+* Ω)
    {n : ℕ} (a : Fin n → L) (b : Fin n → Ω)
    (hab : ∀ P : MvPolynomial (Fin n) k, eval₂ κL a P = 0 → eval₂ κΩ b P = 0) (i : Fin n)
    (hb : ∀ p : Polynomial k, p ≠ 0 → p.eval₂ κΩ (b i) ≠ 0)
    (halg : ∀ P : MvPolynomial (Fin n) k, ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.eval₂RingHom κL (a i))).eval (eval₂ κL a P) = 0)
    (P : MvPolynomial (Fin n) k) (hP : eval₂ κΩ b P = 0) : eval₂ κL a P = 0 := by
  by_contra hne
  set f := eval₂ κL a P
  set ψ : Polynomial k →+* MvPolynomial (Fin n) k := Polynomial.eval₂RingHom C (X i)
  have hψa : (eval₂Hom κL a).comp ψ = Polynomial.eval₂RingHom κL (a i) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hψb : (eval₂Hom κΩ b).comp ψ = Polynomial.eval₂RingHom κΩ (b i) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hc0 : ∀ R : Polynomial (Polynomial k), R.coeff 0 ≠ 0 →
      (R.map (Polynomial.eval₂RingHom κL (a i))).eval f = 0 → False := by
    intro R hR0 hRf
    have hG : eval₂Hom κL a ((R.map ψ).eval P) =
        (R.map (Polynomial.eval₂RingHom κL (a i))).eval f := by
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hψa, coe_eval₂Hom]
    have h2 := hab _ (by rw [← coe_eval₂Hom, hG, hRf])
    rw [Polynomial.eval_map, ← coe_eval₂Hom, Polynomial.hom_eval₂, hψb, coe_eval₂Hom, hP,
      Polynomial.eval₂_at_zero] at h2
    exact hb _ hR0 h2
  have key : ∀ m, ∀ R : Polynomial (Polynomial k), R.natDegree ≤ m → R ≠ 0 →
      (R.map (Polynomial.eval₂RingHom κL (a i))).eval f = 0 → False := by
    intro m
    induction m with
    | zero =>
      intro R hR hR0 hRf
      by_cases h0 : R.coeff 0 = 0
      · exact hR0 (by rw [Polynomial.eq_C_of_natDegree_le_zero hR, h0, map_zero])
      · exact hc0 R h0 hRf
    | succ m ih =>
      intro R hR hR0 hRf
      by_cases h0 : R.coeff 0 = 0
      · have hX : R = Polynomial.X * R.divX := by
          have := Polynomial.X_mul_divX_add R
          rw [h0, map_zero, add_zero] at this
          exact this.symm
        refine ih R.divX ?_ ?_ ?_
        · rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
          omega
        · intro hd
          apply hR0
          rw [hX, hd, mul_zero]
        · rw [hX, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_X,
            Polynomial.eval_X] at hRf
          exact (mul_eq_zero.mp hRf).resolve_left hne
      · exact hc0 R h0 hRf
  obtain ⟨R, hR, hRf⟩ := halg P
  exact key _ R le_rfl hR hRf

theorem eval2_mem_subfield {k L : Type*} [Field k] [Field L] (κ : k →+* L) {n : ℕ} (S : Subfield L)
    (hκ : ∀ c, κ c ∈ S) (a : Fin n → L) (ha : ∀ i, a i ∈ S) (P : MvPolynomial (Fin n) k) :
    eval₂ κ a P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [eval₂_C]; exact hκ c
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | mul_X p i hp => rw [eval₂_mul, eval₂_X]; exact mul_mem hp (ha i)

theorem eval2_polynomial_eval2_C_X {k L : Type*} [Field k] [Field L] (κ : k →+* L) {n : ℕ} (a : Fin n → L)
    (i : Fin n) (p : Polynomial k) :
    eval₂ κ a (p.eval₂ C (X i)) = p.eval₂ κ (a i) := by
  rw [← coe_eval₂Hom, Polynomial.hom_eval₂, eval₂Hom_comp_C, coe_eval₂Hom, eval₂_X]

theorem eval2_chart_eq_zero_iff (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) {Ω : Type} [Field Ω]
    [Algebra HH Ω] (Q : Fin (d + 1) → Ω)
    (hθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0) (y : Y)
    (hY : ∀ (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K), P.IsHomogeneous n →
      eval₂ (extensionConstHom K d HH) (u y) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P = 0) (j : Fin (d + 1))
    (hQj : Q j ≠ 0) (P : MvPolynomial (Fin (d + 1)) K) :
    eval₂ (extensionConstHom K d HH) (fun k => u y k / u y j) P = 0 ↔
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) (fun k => Q k / Q j) P = 0 := by
  have huj : u y j ≠ 0 := h.2.2.2.1 y j
  have hab : ∀ P : MvPolynomial (Fin (d + 1)) K,
      eval₂ (extensionConstHom K d HH) (fun k => u y k / u y j) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) (fun k => Q k / Q j) P = 0 :=
    fun P hP => eval2_div_eq_zero_of_homogeneous_vanishing _ _ (u y) Q j huj hQj hY P hP
  refine ⟨hab P, fun hP => ?_⟩
  have hqj : (fun k => Q k / Q j) j = 1 := div_self hQj
  have hθq : ∑ i, algebraMap HH Ω (extensionVar K d HH i) * (fun k => Q k / Q j) i = 0 := by
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, hθ, zero_div]
  obtain ⟨i, hi⟩ := q_trans (K := K) (HH := HH) _ j hqj hθq
  have hmem : ∀ k, u y k / u y j ∈ pointCoordSubfield K d HH u y := fun k =>
    div_mem (u_mem_F y k) (u_mem_F y j)
  have htr : ∀ p : Polynomial K, p ≠ 0 → p.eval₂ (extensionConstHom K d HH) (u y i / u y j) ≠ 0 := by
    intro p hp hp0
    apply hi p hp
    have := hab (p.eval₂ C (X i)) (by rw [eval2_polynomial_eval2_C_X]; exact hp0)
    rwa [eval2_polynomial_eval2_C_X] at this
  refine eval2_eq_zero_of_transcendental_specialisation _ _ _ _ hab i hi (fun P => ?_) P hP
  exact curveAndResidues_lemma4 hK h y _ (hmem i) htr _
    (eval2_mem_subfield _ _ (κ_mem_F y) _ hmem P)

theorem eval2_eq_zero_iff_eval2_div_eq_zero (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) {Ω : Type} [Field Ω]
    [Algebra HH Ω] (Q : Fin (d + 1) → Ω) (hQ : Q ≠ 0)
    (hθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0) (y : Y)
    (hY : ∀ (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K), P.IsHomogeneous n →
      eval₂ (extensionConstHom K d HH) (u y) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P = 0) :
    Q 0 ≠ 0 ∧ ∀ P : MvPolynomial (Fin (d + 1)) K,
      (eval₂ (extensionConstHom K d HH) (u y) P = 0 ↔
        eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) (fun j => Q j / Q 0) P = 0) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hQ
  have h0 : Q 0 ≠ 0 := by
    intro hQ0
    have h1 := (eval2_chart_eq_zero_iff hK h Q hθ y hY j hj (X 0)).mpr (by rw [eval₂_X, hQ0, zero_div])
    rw [eval₂_X, h.2.2.1 y, one_div, inv_eq_zero] at h1
    exact h.2.2.2.1 y j h1
  refine ⟨h0, fun P => ?_⟩
  have e : (fun k => u y k / u y 0) = u y := funext fun k => by rw [h.2.2.1 y, div_one]
  have h2 := eval2_chart_eq_zero_iff hK h Q hθ y hY 0 h0 P
  rwa [e] at h2

end
