import Mathlib

namespace AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

open MvPowerSeries Module

noncomputable section

variable {K : Type*} [Field K] {R : ℕ}

def seriesMatrixCoeff (k : ℕ) (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) :
    Matrix (Fin R) (Fin R) K :=
  M.map (coeff (Finsupp.single 0 k))

def seriesMatrixOfCoeff (s : ℕ → Matrix (Fin R) (Fin R) K) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K) :=
  fun i j => fun I => s (I 0) i j

theorem finsupp_fin_one_eq_single (I : Fin 1 →₀ ℕ) : I = Finsupp.single 0 (I 0) := by
  ext
  show I 0 = (Finsupp.single 0 (I 0)) 0
  rw [Finsupp.single_eq_same]

theorem coeff_single_X_fin_one (j : ℕ) :
    coeff (Finsupp.single 0 j) (X (0 : Fin 1) : MvPowerSeries (Fin 1) K) = if j = 1 then 1 else 0 := by
  rw [coeff_X]
  by_cases hj : j = 1
  · subst hj; simp
  · rw [if_neg hj, if_neg]
    intro h; exact hj ((Finsupp.single_injective (0 : Fin 1)) h)

theorem seriesMatrixCoeff_seriesMatrixOfCoeff (s : ℕ → Matrix (Fin R) (Fin R) K) (k : ℕ) :
    seriesMatrixCoeff k (seriesMatrixOfCoeff s) = s k := by
  ext i j
  show s ((Finsupp.single (0 : Fin 1) k) 0) i j = s k i j
  rw [Finsupp.single_eq_same]

theorem seriesMatrix_ext_coeff {M N : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)}
    (h : ∀ k, seriesMatrixCoeff k M = seriesMatrixCoeff k N) : M = N := by
  ext i j I
  rw [finsupp_fin_one_eq_single I]
  exact congrFun (congrFun (h (I 0)) i) j

theorem coeff_single_mul_eq_sum_range (f g : MvPowerSeries (Fin 1) K) (k : ℕ) :
    coeff (Finsupp.single 0 k) (f * g) = ∑ j ∈ Finset.range (k + 1),
      coeff (Finsupp.single 0 j) f * coeff (Finsupp.single 0 (k - j)) g := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem seriesMatrixCoeff_mul (M N : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) (k : ℕ) :
    seriesMatrixCoeff k (M * N) = ∑ j ∈ Finset.range (k + 1), seriesMatrixCoeff j M * seriesMatrixCoeff (k - j) N := by
  ext i l
  simp only [seriesMatrixCoeff, Matrix.map_apply, Matrix.mul_apply, map_sum, coeff_single_mul_eq_sum_range,
    Matrix.sum_apply]
  exact Finset.sum_comm

theorem seriesMatrixCoeff_add (M N : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) (k : ℕ) :
    seriesMatrixCoeff k (M + N) = seriesMatrixCoeff k M + seriesMatrixCoeff k N := by
  ext i j
  simp [seriesMatrixCoeff]

theorem seriesMatrixCoeff_C (c : Matrix (Fin R) (Fin R) K) (k : ℕ) :
    seriesMatrixCoeff k (c.map C) = if k = 0 then c else 0 := by
  ext i j
  simp only [seriesMatrixCoeff, Matrix.map_apply, coeff_C]
  by_cases hk : k = 0
  · subst hk; simp
  · have : Finsupp.single (0 : Fin 1) k ≠ 0 := by
      intro h; exact hk (by simpa using congrArg (fun I => I 0) h)
    simp [hk, this]

theorem coeff_X_mul_pderiv₂ (f : MvPowerSeries (Fin 1) K) (k : ℕ) :
    coeff (Finsupp.single 0 k) (X 0 * pderiv (R := K) 0 f) = (k : K) * coeff (Finsupp.single 0 k) f := by
  rw [coeff_single_mul_eq_sum_range]
  cases k with
  | zero =>
    simp [coeff_single_X_fin_one]
  | succ k =>
    rw [Finset.sum_eq_single 1]
    · have hk : k + 1 - 1 = k := by omega
      rw [hk, coeff_single_X_fin_one, if_pos rfl, one_mul, coeff_pderiv, ← Finsupp.single_add,
        Finsupp.single_eq_same]
      push_cast
      ring
    · intro j _ hj
      rw [coeff_single_X_fin_one, if_neg hj, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem seriesMatrixCoeff_map_X_mul_pderiv (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) (k : ℕ) :
    seriesMatrixCoeff k (M.map (fun f => X 0 * pderiv (R := K) 0 f)) = (k : K) • seriesMatrixCoeff k M := by
  ext i j
  simp [seriesMatrixCoeff, coeff_X_mul_pderiv₂]

def idempotentBlockSolve (e : Matrix (Fin R) (Fin R) K) (k : ℕ) (Z : Matrix (Fin R) (Fin R) K) :
    Matrix (Fin R) (Fin R) K :=
  ((k : K)⁻¹) • (e * Z * e) + ((k : K) + 1)⁻¹ • (e * Z * (1 - e)) +
    ((k : K) - 1)⁻¹ • ((1 - e) * Z * e) + ((k : K)⁻¹) • ((1 - e) * Z * (1 - e))

theorem idempotentBlockSolve_spec [CharZero K] (e Z : Matrix (Fin R) (Fin R) K) (he : e * e = e) (k : ℕ)
    (hk : 1 ≤ k) :
    (k : K) • idempotentBlockSolve e k Z + e * idempotentBlockSolve e k Z - idempotentBlockSolve e k Z * e =
      Z - (if k = 1 then (1 - e) * Z * e else 0) := by
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h0' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h1 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, h0, sub_zero]
  set Z1 := e * Z * e with hZ1
  set Z2 := e * Z * (1 - e) with hZ2
  set Z3 := (1 - e) * Z * e with hZ3
  set Z4 := (1 - e) * Z * (1 - e) with hZ4
  have a1 : e * Z1 = Z1 := by rw [hZ1, ← mul_assoc, ← mul_assoc, he]
  have a2 : Z1 * e = Z1 := by rw [hZ1, mul_assoc, he]
  have b1 : e * Z2 = Z2 := by rw [hZ2, ← mul_assoc, ← mul_assoc, he]
  have b2 : Z2 * e = 0 := by rw [hZ2, mul_assoc, h0', mul_zero]
  have c1 : e * Z3 = 0 := by rw [hZ3, ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  have c2 : Z3 * e = Z3 := by rw [hZ3, mul_assoc, he]
  have d1 : e * Z4 = 0 := by rw [hZ4, ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  have d2 : Z4 * e = 0 := by rw [hZ4, mul_assoc, h0', mul_zero]
  have hZ : Z = Z1 + Z2 + Z3 + Z4 := by
    rw [hZ1, hZ2, hZ3, hZ4]; noncomm_ring
  have hk0 : (k : K) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  unfold idempotentBlockSolve
  rw [← hZ1, ← hZ2, ← hZ3, ← hZ4]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, a1, a2, b1, b2,
    c1, c2, d1, d2, smul_zero]
  by_cases hk1' : k = 1
  · subst hk1'
    rw [if_pos rfl]
    conv_rhs => rw [hZ]
    simp only [Nat.cast_one, sub_self, inv_zero, zero_smul]
    match_scalars <;> (field_simp; try ring)
  · rw [if_neg hk1']
    have hk2 : (k : K) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hk1'
    conv_rhs => rw [hZ]
    match_scalars <;> (field_simp; try ring)

def normalFormRecCoeff (A : ℕ → Matrix (Fin R) (Fin R) K) : ℕ → Matrix (Fin R) (Fin R) K
  | 0 => 1
  | k + 1 => -idempotentBlockSolve (A 0) (k + 1) (∑ j : Fin (k + 1), A (j + 1) * normalFormRecCoeff A (k - j))
decreasing_by all_goals simp_wf

theorem normalFormRecCoeff_zero (A : ℕ → Matrix (Fin R) (Fin R) K) : normalFormRecCoeff A 0 = 1 := by
  rw [normalFormRecCoeff]

theorem normalFormRecCoeff_succ (A : ℕ → Matrix (Fin R) (Fin R) K) (k : ℕ) :
    normalFormRecCoeff A (k + 1) =
      -idempotentBlockSolve (A 0) (k + 1) (∑ j : Fin (k + 1), A (j + 1) * normalFormRecCoeff A (k - j)) := by
  rw [normalFormRecCoeff]

theorem X_mul_pderiv_add_mul_eq_of_idempotent [CharZero K] (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K))
    (he : seriesMatrixCoeff 0 A * seriesMatrixCoeff 0 A = seriesMatrixCoeff 0 A)
    (hob : (1 - seriesMatrixCoeff 0 A) * seriesMatrixCoeff 1 A * seriesMatrixCoeff 0 A = 0) :
    (seriesMatrixOfCoeff (normalFormRecCoeff fun k => seriesMatrixCoeff k A)).map (fun f => X 0 * pderiv (R := K) 0 f) +
        A * seriesMatrixOfCoeff (normalFormRecCoeff fun k => seriesMatrixCoeff k A) =
      seriesMatrixOfCoeff (normalFormRecCoeff fun k => seriesMatrixCoeff k A) * (seriesMatrixCoeff 0 A).map C := by
  set e := seriesMatrixCoeff 0 A with he_def
  set hs := normalFormRecCoeff fun k => seriesMatrixCoeff k A with hs_def
  apply seriesMatrix_ext_coeff
  intro k
  rw [seriesMatrixCoeff_add, seriesMatrixCoeff_map_X_mul_pderiv, seriesMatrixCoeff_mul, seriesMatrixCoeff_mul, seriesMatrixCoeff_seriesMatrixOfCoeff]
  have hr : ∑ j ∈ Finset.range (k + 1), seriesMatrixCoeff j (seriesMatrixOfCoeff hs) * seriesMatrixCoeff (k - j) (e.map C) =
      hs k * e := by
    rw [Finset.sum_eq_single k]
    · rw [seriesMatrixCoeff_seriesMatrixOfCoeff, seriesMatrixCoeff_C, Nat.sub_self, if_pos rfl]
    · intro j hj hjk
      have : k - j ≠ 0 := by
        have := Finset.mem_range.1 hj; omega
      rw [seriesMatrixCoeff_C, if_neg this, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) h
  rw [hr]
  simp only [seriesMatrixCoeff_seriesMatrixOfCoeff]
  cases k with
  | zero =>
    simp [hs_def, normalFormRecCoeff_zero, ← he_def]
  | succ k =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hZ : ∑ j ∈ Finset.range (k + 1), seriesMatrixCoeff (j + 1) A * hs (k + 1 - (j + 1)) =
        ∑ j : Fin (k + 1), seriesMatrixCoeff (j + 1) A * hs (k - j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      omega
    rw [hZ]
    set Z := ∑ j : Fin (k + 1), seriesMatrixCoeff (j + 1) A * hs (k - j) with hZdef
    have hH : hs (k + 1) = -idempotentBlockSolve e (k + 1) Z := by
      rw [hs_def, normalFormRecCoeff_succ]
    have hspec := idempotentBlockSolve_spec e Z he (k + 1) (by omega)
    rw [hH, ← he_def]
    have key : ((k + 1 : ℕ) : K) • -idempotentBlockSolve e (k + 1) Z + (Z + e * -idempotentBlockSolve e (k + 1) Z) -
        -idempotentBlockSolve e (k + 1) Z * e = if k + 1 = 1 then (1 - e) * Z * e else 0 := by
      generalize (if k + 1 = 1 then (1 - e) * Z * e else 0) = I at hspec ⊢
      generalize idempotentBlockSolve e (k + 1) Z = S at hspec ⊢
      rw [smul_neg, Matrix.mul_neg, Matrix.neg_mul]
      have hI : I = Z - (((k + 1 : ℕ) : K) • S + e * S - S * e) := by rw [hspec]; abel
      rw [hI]
      abel
    rw [← sub_eq_zero, key]
    split_ifs with hk
    · have hk0 : k = 0 := by omega
      subst hk0
      have hZ1 : Z = seriesMatrixCoeff 1 A := by
        rw [hZdef, Fin.sum_univ_one]
        simp [hs_def, normalFormRecCoeff_zero]
      rw [hZ1, hob]
    · rfl

theorem exists_conj_diagonal_of_idempotent (e : Matrix (Fin R) (Fin R) K) (he : e * e = e) :
    ∃ g0 : Matrix (Fin R) (Fin R) K, IsUnit g0 ∧ ∃ Q : Finset (Fin R),
      e * g0 = g0 * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (Fin R → K) →ₗ[K] (Fin R → K), f = Matrix.toLin' e := ⟨_, rfl⟩
  have hff : ∀ x, f (f x) = f x := by
    intro x
    rw [hf, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, he]
  obtain ⟨ι1, b1⟩ : ∃ ι1 : Type _, Nonempty (Basis ι1 K (LinearMap.range f)) :=
    ⟨_, ⟨Basis.ofVectorSpace K (LinearMap.range f)⟩⟩
  obtain ⟨ι2, b2⟩ : ∃ ι2 : Type _, Nonempty (Basis ι2 K (LinearMap.ker f)) :=
    ⟨_, ⟨Basis.ofVectorSpace K (LinearMap.ker f)⟩⟩
  obtain ⟨b1⟩ := b1
  obtain ⟨b2⟩ := b2
  obtain ⟨v1, hv1⟩ : ∃ v1 : ι1 → (Fin R → K), v1 = ⇑(LinearMap.range f).subtype ∘ ⇑b1 :=
    ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v2 : ι2 → (Fin R → K), v2 = ⇑(LinearMap.ker f).subtype ∘ ⇑b2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι1 ⊕ ι2 → (Fin R → K), v = Sum.elim v1 v2 := ⟨_, rfl⟩
  have hli : LinearIndependent K v := by
    rw [hv]
    refine LinearIndependent.sum_type ?_ ?_ ?_
    · rw [hv1]; exact b1.linearIndependent.map' _ (Submodule.ker_subtype _)
    · rw [hv2]; exact b2.linearIndependent.map' _ (Submodule.ker_subtype _)
    · rw [hv1, hv2, Submodule.disjoint_def]
      intro x h1 h2
      have h1' : x ∈ LinearMap.range f :=
        (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b1 i).2)) h1
      have h2' : x ∈ LinearMap.ker f :=
        (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b2 i).2)) h2
      obtain ⟨y, rfl⟩ := h1'
      rw [LinearMap.mem_ker, hff] at h2'
      exact h2'
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    have hx : x = f x + (x - f x) := by abel
    rw [hx]
    refine Submodule.add_mem _ ?_ ?_
    · have hy : (⟨f x, LinearMap.mem_range_self f x⟩ : LinearMap.range f) ∈
          Submodule.span K (Set.range b1) := by rw [b1.span_eq]; trivial
      have hm := Submodule.mem_map_of_mem (f := (LinearMap.range f).subtype) hy
      rw [Submodule.map_span] at hm
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Sum.inl i, by rw [hv, hv1]; rfl⟩
    · have hk : x - f x ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, hff, sub_self]
      have hy : (⟨x - f x, hk⟩ : LinearMap.ker f) ∈ Submodule.span K (Set.range b2) := by
        rw [b2.span_eq]; trivial
      have hm := Submodule.mem_map_of_mem (f := (LinearMap.ker f).subtype) hy
      rw [Submodule.map_span] at hm
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Sum.inr i, by rw [hv, hv2]; rfl⟩
  let bv := Basis.mk hli hsp
  have : Finite (ι1 ⊕ ι2) := Module.Finite.finite_basis bv
  haveI : Fintype (ι1 ⊕ ι2) := Fintype.ofFinite _
  have hcard : Fintype.card (ι1 ⊕ ι2) = R := by
    rw [← Module.finrank_eq_card_basis bv, Module.finrank_fin_fun]
  let σ := Fintype.equivFinOfCardEq hcard
  let bv' := bv.reindex σ
  refine ⟨(Pi.basisFun K (Fin R)).toMatrix bv', ?_,
    Finset.univ.filter (fun i => (σ.symm i).isLeft), ?_⟩
  · haveI := Basis.invertibleToMatrix (Pi.basisFun K (Fin R)) bv'
    exact isUnit_of_invertible _
  · have hcol : ∀ j l, (Pi.basisFun K (Fin R)).toMatrix bv' l j = v (σ.symm j) l := by
      intro j l
      rw [Basis.toMatrix_apply, Pi.basisFun_repr, Basis.reindex_apply, Basis.mk_apply]
    ext i j
    rw [Matrix.mul_diagonal]
    have hmv : (e * (Pi.basisFun K (Fin R)).toMatrix bv') i j = f (v (σ.symm j)) i := by
      rw [hf, Matrix.toLin'_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp only [hcol]
    rw [hmv, hcol]
    rcases hs : σ.symm j with i1 | i2
    · have hin : j ∈ Finset.univ.filter (fun i => (σ.symm i).isLeft) := by
        simp [hs]
      rw [if_pos hin, mul_one]
      rw [hv, Sum.elim_inl, hv1]
      show f (b1 i1 : Fin R → K) i = (b1 i1 : Fin R → K) i
      obtain ⟨y, hy⟩ := (b1 i1).2
      rw [← hy, hff]
    · have hin : j ∉ Finset.univ.filter (fun i => (σ.symm i).isLeft) := by
        simp [hs]
      rw [if_neg hin, mul_zero]
      rw [hv, Sum.elim_inr, hv2]
      show f (b2 i2 : Fin R → K) i = 0
      rw [LinearMap.mem_ker.1 (b2 i2).2]
      rfl

theorem map_X_mul_pderiv_mul_map_C (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K))
    (c : Matrix (Fin R) (Fin R) K) :
    (M * c.map C).map (fun f => X 0 * pderiv (R := K) 0 f) =
      M.map (fun f => X 0 * pderiv (R := K) 0 f) * c.map C := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, pderiv_C, smul_zero, zero_add, smul_eq_mul]
  ring

theorem map_constantCoeff_eq_seriesMatrixCoeff_zero (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) :
    M.map constantCoeff = seriesMatrixCoeff 0 M := by
  ext i j
  simp [seriesMatrixCoeff]

theorem nf_core [CharZero K] (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K))
    (h1 : A.map constantCoeff * A.map constantCoeff = A.map constantCoeff)
    (h2 : (1 - A.map constantCoeff) * A.map (coeff (Finsupp.single 0 1)) * A.map constantCoeff = 0) :
    ∃ g : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K), IsUnit g ∧ ∃ Q : Finset (Fin R),
      g.map (fun f => X 0 * pderiv (R := K) 0 f) + A * g =
        g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) := by
  rw [map_constantCoeff_eq_seriesMatrixCoeff_zero] at h1 h2
  have h2' : (1 - seriesMatrixCoeff 0 A) * seriesMatrixCoeff 1 A * seriesMatrixCoeff 0 A = 0 := h2
  obtain ⟨g0, hg0, Q, hQ⟩ := exists_conj_diagonal_of_idempotent (seriesMatrixCoeff 0 A) h1
  set h := seriesMatrixOfCoeff (normalFormRecCoeff fun k => seriesMatrixCoeff k A) with hh
  have hsol := X_mul_pderiv_add_mul_eq_of_idempotent A h1 h2'
  rw [← hh] at hsol
  refine ⟨h * g0.map C, ?_, Q, ?_⟩
  · refine IsUnit.mul ?_ (hg0.map (RingHom.mapMatrix (C (σ := Fin 1) (R := K))))
    rw [Matrix.isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff,
      RingHom.map_det]
    have : (RingHom.mapMatrix (constantCoeff (σ := Fin 1) (R := K))) h = 1 := by
      show h.map constantCoeff = 1
      rw [map_constantCoeff_eq_seriesMatrixCoeff_zero, hh, seriesMatrixCoeff_seriesMatrixOfCoeff, normalFormRecCoeff_zero]
    rw [this, Matrix.det_one]
    exact isUnit_one
  · rw [map_X_mul_pderiv_mul_map_C, ← Matrix.mul_assoc, ← Matrix.add_mul, hsol, Matrix.mul_assoc,
      ← Matrix.map_mul, hQ, Matrix.map_mul, ← Matrix.mul_assoc]
    congr 1
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext i
    split_ifs <;> simp

end
end AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm
