import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Polynomial Matrix TensorProduct

variable {S O B R : Type} [CommRing S] [Ring O] [Algebra S O] [CommRing B] [Algebra S B] [CommRing R]
  [Algebra S R] {n : ℕ}

structure FactorSet (tr : O →ₗ[S] S) (a : O) (F : S[X]) (x y : B) where
  form : O →ₗ[S] O →ₗ[S] B
  diag : O → S[X]
  top : B →ₗ[S] S
  top_form : ∀ z w, top (form z w) = tr (z * w)
  mul_fst : ∀ z w, form (a * z) w = x * form z w
  fst_mul : ∀ z w, form (z * a) w = y * form z w
  mul_snd : ∀ z w, form z (a * w) = y * form z w
  snd_mul : ∀ z w, form z (w * a) = x * form z w
  minor : ∀ z w z' w', form z w * form z' w' = form z w' * form z' w
  dvd : ∀ z w, y - x ∣ form z w - aeval x (diag z) * aeval x (diag w)
  diag_one : diag 1 = derivative F
  mem : ∀ (q : Ideal S) z, (∀ w, tr (z * w) ∈ q) → ∀ w, form z w ∈ q • (⊤ : Submodule S B)

namespace FactorSet

theorem adjugate_minor {M : Matrix (Fin n) (Fin n) R} (h : M.det = 0) (i j k l : Fin n) :
    M.adjugate i j * M.adjugate k l = M.adjugate k j * M.adjugate i l := by
  set M' := M.updateRow j (Pi.single i 1)
  have h1 : M' * M.adjugate = updateRow 0 j (M.adjugate i) := by
    rw [updateRow_mul, mul_adjugate, h, zero_smul, single_one_vecMul]; rfl
  have h2 : M'.adjugate k j = M.adjugate k j := by simp [M', adjugate_apply]
  have : (M'.adjugate * M' * M.adjugate) k l = (M'.adjugate * (M' * M.adjugate)) k l := by
    rw [mul_assoc]
  rw [adjugate_mul, smul_mul_assoc, one_mul, h1] at this
  simpa [Matrix.mul_apply, updateRow_apply, h2, adjugate_apply M i j] using this

theorem adjugate_mul_mul {M : Matrix (Fin n) (Fin n) R} (h : M.det = 0) (w : Matrix (Fin n) (Fin n) R) :
    M.adjugate * w * M.adjugate = (M.adjugate * w).trace • M.adjugate := by
  ext i l
  simp only [Matrix.mul_apply, trace, diag_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
    linear_combination w j k * adjugate_minor h i j k l

variable {F : S[X]} {G : S[X][X]}

theorem adjugate_charmatrix (hG : F.map C - C F = (X - C X) * G) {A : Matrix (Fin n) (Fin n) R}
    (hF : F.map (algebraMap S R) = A.charpoly) :
    matPolyEquiv A.charmatrix.adjugate = G.map (aeval A : S[X] →ₐ[S] _).toRingHom := by
  have h0 : aeval A F = 0 := by rw [← aeval_map_algebraMap R, hF, aeval_self_charpoly]
  have h1 := congrArg matPolyEquiv (mul_adjugate A.charmatrix)
  rw [_root_.map_mul, matPolyEquiv_charmatrix, matPolyEquiv_smul_one, ← Matrix.charpoly, ← hF] at h1
  have h2 := congrArg (Polynomial.map (aeval A : S[X] →ₐ[S] _).toRingHom) hG
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, h0, aeval_X, C_0, sub_zero] at h2
  refine (monic_X_sub_C A).isRegular.left (h1.trans (Eq.trans (Polynomial.ext fun i => ?_) h2))
  simp [← IsScalarTower.algebraMap_apply]

theorem adjugate_eq_sum (hG : F.map C - C F = (X - C X) * G) {A : Matrix (Fin n) (Fin n) R}
    (hF : F.map (algebraMap S R) = A.charpoly) (x : R) :
    (scalar _ x - A).adjugate = ∑ i ∈ .range (G.natDegree + 1), x ^ i • aeval A (G.coeff i) := by
  have h : scalar _ x - A = (evalRingHom x).mapMatrix A.charmatrix := by
    rw [RingHom.mapMatrix_apply, coe_evalRingHom, ← matPolyEquiv_eval_eq_map, matPolyEquiv_charmatrix]
    simp
  rw [h, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, coe_evalRingHom, ← matPolyEquiv_eval_eq_map,
    adjugate_charmatrix hG hF, eval_map, eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← _root_.map_pow, smul_eq_mul_diagonal]; rfl

theorem coeff_derivative_eq_trace (hG : F.map C - C F = (X - C X) * G) {A : Matrix (Fin n) (Fin n) R}
    (hF : F.map (algebraMap S R) = A.charpoly) (i : ℕ) :
    algebraMap S R ((derivative F).coeff i) = (aeval A (G.coeff i)).trace := by
  have h : A.charmatrix.map derivative = 1 :=
    Matrix.ext fun k l => by by_cases e : k = l <;> simp [e, one_apply]
  rw [← coeff_map, ← derivative_map, hF, Matrix.charpoly, Charpoly.derivative_det, h, mul_one]
  simp [trace, ← matPolyEquiv_coeff_apply, adjugate_charmatrix hG hF]

theorem nonempty_of_injective (κ : O →ₐ[S] Matrix (Fin n) (Fin n) R) (j : B →ₐ[S] R)
    (hj : Function.Injective j) {tr : O →ₗ[S] S} (htr : ∀ z, algebraMap S R (tr z) = (κ z).trace) {a : O}
    (hF : F.map (algebraMap S R) = (κ a).charpoly) (hG : F.map C - C F = (X - C X) * G) (hm : G.Monic)
    {x y : B} (hx : aeval x F = 0) (hy : aeval y F = 0) (top : B →ₗ[S] S)
    (htop : ∀ i ≤ G.natDegree, ∀ k ≤ G.natDegree,
      top (x ^ i * y ^ k) = if k = G.natDegree then if i = G.natDegree then 1 else 0 else 0) :
    Nonempty (FactorSet tr a F x y) := by
  have inj : Function.Injective (algebraMap S R) := fun s t h => by
    rw [← j.commutes, ← j.commutes] at h
    simpa [← Algebra.smul_def, htop] using
      congrArg (fun b => top (b * (x ^ G.natDegree * y ^ G.natDegree))) (hj h)
  let I := Finset.range (G.natDegree + 1)
  let e (i : ℕ) : O := aeval a (G.coeff i)
  let β (v : B) : O →ₗ[S] O →ₗ[S] B := ∑ i ∈ I, ∑ k ∈ I,
    ((LinearMap.mul S O).compl₁₂ (.mulLeft S (e i)) (.mulLeft S (e k))).compr₂
      (tr.smulRight (x ^ i * v ^ k))
  have hβ (v z w) : β v z w = ∑ i ∈ I, ∑ k ∈ I, tr (e i * z * (e k * w)) • (x ^ i * v ^ k) := by
    simp [β]
  clear_value β
  let d (z : O) : S[X] := ∑ i ∈ I, tr (e i * z) • X ^ i
  let E (v : B) := (scalar (Fin n) (j v) - κ a).adjugate
  have hE (v) : E v = ∑ i ∈ I, j v ^ i • κ (e i) := by
    simp only [E, adjugate_eq_sum hG hF, e, aeval_algHom_apply, I]
  have det {v : B} (h : aeval v F = 0) : (scalar (Fin n) (j v) - κ a).det = 0 := by
    rw [← eval_charpoly, ← hF, eval_map_algebraMap, aeval_algHom_apply, h, _root_.map_zero]
  have Ea {v : B} (h : aeval v F = 0) : E v * κ a = j v • E v := by
    have := adjugate_mul (scalar (Fin n) (j v) - κ a)
    rw [det h, zero_smul, mul_sub, sub_eq_zero] at this
    exact this.symm.trans (smul_eq_mul_diagonal _ _).symm
  have aE {v : B} (h : aeval v F = 0) : κ a * E v = j v • E v := by
    have := mul_adjugate (scalar (Fin n) (j v) - κ a)
    rw [det h, zero_smul, sub_mul, sub_eq_zero] at this
    exact this.symm.trans (smul_eq_diagonal_mul _ _).symm
  have one {v : B} (h : aeval v F = 0) (z w) :
      (E v * z * E v * w).trace = (E v * z).trace * (E v * w).trace := by
    rw [adjugate_mul_mul (det h), smul_mul_assoc, trace_smul]; rfl
  clear_value E
  have jβ (v z w) : j (β v z w) = (E x * κ z * E v * κ w).trace := by
    rw [hβ, hE, hE, mul_assoc, Finset.sum_mul _ _ (κ z), Finset.sum_mul _ _ (κ w), Finset.sum_mul_sum]
    simp only [map_sum, trace_sum, smul_mul_assoc, mul_smul_comm, trace_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul, Algebra.smul_def, _root_.map_mul, j.commutes, htr, _root_.map_pow]
    ring
  have jd (z) : j (aeval x (d z)) = (E x * κ z).trace := by
    simp only [d, hE, map_sum, Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [_root_.map_smul, _root_.map_smul, aeval_X_pow, _root_.map_pow, Algebra.smul_def, htr,
        _root_.map_mul, smul_eq_mul, mul_comm]
  refine ⟨β y, d, top, fun z w => ?_, fun z w => hj ?_, fun z w => hj ?_, fun z w => hj ?_,
    fun z w => hj ?_, fun z w z' w' => hj ?_, fun z w => ?_, Polynomial.ext fun i => inj ?_,
    fun q z h w => ?_⟩
  · simp only [hβ, map_sum, _root_.map_smul]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk =>
      congrArg (tr (e i * z * (e k * w)) • ·)
        (htop i (Finset.mem_range_succ_iff.1 hi) k (Finset.mem_range_succ_iff.1 hk))]
    simp [e, hm.leadingCoeff]
  · simp only [_root_.map_mul, jβ, ← mul_assoc, Ea hx, smul_mul_assoc, trace_smul, smul_eq_mul]
  · simp only [_root_.map_mul, jβ, ← mul_assoc]
    rw [mul_assoc _ (κ a), aE hy]; simp
  · simp only [_root_.map_mul, jβ, ← mul_assoc]
    rw [mul_assoc _ _ (κ a), Ea hy]; simp
  · simp only [_root_.map_mul, jβ, ← mul_assoc]
    rw [trace_mul_comm]; simp [← mul_assoc, aE hx]
  · simp only [_root_.map_mul, jβ]
    have h1 := one hx (κ z * E y * κ w) (κ z' * E y * κ w')
    have h2 := one hy (κ w * E x * κ z') (κ w' * E x * κ z)
    have c (u v) : (E x * κ u * v).trace = (v * E x * κ u).trace := by rw [trace_mul_comm, mul_assoc]
    have c1 := c z (E y * κ w * E x * κ z' * E y * κ w')
    have c2 := c z (E y * κ w')
    have c3 := c z' (E y * κ w)
    simp only [← mul_assoc] at h1 h2 c1 c2 c3
    rw [← h1, c1, h2, c2, c3, mul_comm]
  · rw [show aeval x (d z) * aeval x (d w) = β x z w from
      hj (by rw [_root_.map_mul, jβ, jd, jd, one hx])]
    simp only [hβ, ← Finset.sum_sub_distrib, Algebra.smul_def, ← mul_sub]
    exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun k _ =>
      ((sub_dvd_pow_sub_pow y x k).mul_left _).mul_left _
  · rw [coeff_derivative_eq_trace hG hF, aeval_algHom_apply, ← htr]
    congr 1
    simp +contextual [d, I, e, coeff_eq_zero_of_natDegree_lt (p := G)]
  · rw [hβ]
    refine sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem_smul ?_ trivial
    convert h (e k * w * e i) using 1
    exact inj (by rw [htr, htr, mul_assoc, _root_.map_mul, trace_mul_comm]; simp [mul_assoc])

theorem nonempty [FaithfulSMul S R] [Module.Flat S B] (ι : O →ₐ[S] Matrix (Fin n) (Fin n) R)
    {tr : O →ₗ[S] S} (htr : ∀ z, algebraMap S R (tr z) = (ι z).trace) {a : O}
    (hF : F.map (algebraMap S R) = (ι a).charpoly) (hG : F.map C - C F = (X - C X) * G) (hm : G.Monic)
    {x y : B} (hx : aeval x F = 0) (hy : aeval y F = 0) (top : B →ₗ[S] S)
    (htop : ∀ i ≤ G.natDegree, ∀ k ≤ G.natDegree,
      top (x ^ i * y ^ k) = if k = G.natDegree then if i = G.natDegree then 1 else 0 else 0) :
    Nonempty (FactorSet tr a F x y) := by
  let f : R →ₐ[S] R ⊗[S] B := Algebra.TensorProduct.includeLeft
  refine nonempty_of_injective (f.mapMatrix.comp ι) Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective S R))
    (fun z => ?_) ?_ hG hm hx hy top htop
  · rw [← f.commutes, htr]; exact AddMonoidHom.map_trace f _
  · rw [← f.comp_algebraMap, ← Polynomial.map_map, hF, ← charpoly_map]; rfl

theorem exists_ring (hF : F.Monic) {m : ℕ} (hd : F.natDegree = m + 1) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra S B) (_ : Module.Free S B) (_ : Module.Finite S B)
      (π : S[X][X] →ₐ[S] B) (top : B →ₗ[S] S), Function.Surjective π ∧
      RingHom.ker π = Ideal.span {C F, F.map C} ∧ ∀ i ≤ m, ∀ k ≤ m,
        top (π (C X) ^ i * π X ^ k) = if k = m then if i = m then 1 else 0 else 0 := by
  have : Nontrivial S := Nontrivial.of_polynomial_ne (p := F) (q := 0) (by rintro rfl; simp at hd)
  let b := AdjoinRoot.powerBasis' hF
  have hb : b.dim = m + 1 := hd
  have : Nontrivial (AdjoinRoot F) := ⟨_, _, b.basis.ne_zero ⟨m, by omega⟩⟩
  let F' := F.map (AdjoinRoot.of F)
  let b' := AdjoinRoot.powerBasis' (g := F') (hF.map _)
  have hb' : b'.dim = m + 1 := (hF.natDegree_map _).trans hd
  let c := b.basis.smulTower b'.basis
  let f := mapRingHom (AdjoinRoot.mk F)
  have hf : Function.Surjective f := Polynomial.map_surjective _ AdjoinRoot.mk_surjective
  refine ⟨AdjoinRoot F', _, _, .of_basis c, .of_basis c,
    ⟨(AdjoinRoot.mk F').comp f, fun s => by simp [f, AdjoinRoot.algebraMap_eq']⟩,
    c.coord (⟨m, by omega⟩, ⟨m, by omega⟩), AdjoinRoot.mk_surjective.comp hf, ?_, fun i hi k hk => ?_⟩
  · have h1 : RingHom.ker (AdjoinRoot.mk F') = (Ideal.span {F.map C}).map f := by
      rw [Ideal.map_span, Set.image_singleton, coe_mapRingHom, Polynomial.map_map]
      exact Ideal.mk_ker
    have h2 : RingHom.ker (AdjoinRoot.mk F) = Ideal.span {F} := Ideal.mk_ker
    change (RingHom.ker (AdjoinRoot.mk F')).comap f = _
    rw [h1, Ideal.comap_map_of_surjective' _ hf, ker_mapRingHom, h2, Ideal.map_span,
      Set.image_singleton, Ideal.span_insert, sup_comm]
  · have : AdjoinRoot.mk F' (f (C X)) ^ i * AdjoinRoot.mk F' (f X) ^ k =
        c (⟨i, by omega⟩, ⟨k, by omega⟩) := by
      rw [Module.Basis.smulTower_apply, b.basis_eq_pow, b'.basis_eq_pow]
      simp [f, b, b', Algebra.smul_def]
    refine (congrArg _ this).trans ?_
    rw [Module.Basis.coord_apply, c.repr_self, Finsupp.single_apply]
    grind

end FactorSet

end MainClauses.AnabelianReciprocity.Tower.Cyclic
