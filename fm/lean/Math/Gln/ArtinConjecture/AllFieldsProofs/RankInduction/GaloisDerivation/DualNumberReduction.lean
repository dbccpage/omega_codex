import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.ContinuousCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.DualLiftContinuity

section
variable {K : Type} [CommRing K]

def qd (I : Ideal K) : DualNumber K →ₐ[K] DualNumber (K ⧸ I) where
  toFun d := TrivSqZeroExt.inl (Ideal.Quotient.mk I d.fst) + TrivSqZeroExt.inr (Ideal.Quotient.mk I d.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul, smul_eq_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' a := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl', Ideal.Quotient.algebraMap_eq]

@[simp] theorem dualQuotient_fst (I : Ideal K) (d : DualNumber K) :
    (qd I d).fst = Ideal.Quotient.mk I d.fst := by simp [qd]

@[simp] theorem dualQuotient_snd (I : Ideal K) (d : DualNumber K) :
    (qd I d).snd = Ideal.Quotient.mk I d.snd := by simp [qd]

def red (I J : Ideal K) (h : I ≤ J) : DualNumber (K ⧸ I) →ₐ[K] K ⧸ J :=
  (Ideal.Quotient.factorₐ K h).comp (TrivSqZeroExt.fstHom K (K ⧸ I) (K ⧸ I))

theorem red_apply (I J : Ideal K) (h : I ≤ J) (d : DualNumber (K ⧸ I)) :
    red I J h d = Ideal.Quotient.factor h d.fst := rfl

theorem reduction_dualQuotient (I J : Ideal K) (h : I ≤ J) (d : DualNumber K) :
    red I J h (qd I d) = Ideal.Quotient.mk J d.fst := by
  rw [red_apply, dualQuotient_fst, Ideal.Quotient.factor_mk]

end


section
variable {K : Type} [CommRing K] (ι : Type) [Fintype ι] [DecidableEq ι]

theorem pow_entries {R : Type} [CommRing R] (J : Ideal R) (M : Matrix ι ι (DualNumber R))
    (hM : ∀ i j, (M i j).fst ∈ J) (k : ℕ) :
    ∀ i j, ((M ^ (k + 1)) i j).fst ∈ J ^ (k + 1) ∧ ((M ^ (k + 1)) i j).snd ∈ J ^ k := by
  induction k with
  | zero => intro i j; simpa using hM i j
  | succ k ih =>
    intro i j
    rw [pow_succ M (k + 1), Matrix.mul_apply]
    constructor
    · rw [TrivSqZeroExt.fst_sum]
      refine Ideal.sum_mem _ fun l _ => ?_
      rw [TrivSqZeroExt.fst_mul, pow_succ J (k + 1)]
      exact Ideal.mul_mem_mul (ih i l).1 (hM l j)
    · rw [TrivSqZeroExt.snd_sum]
      refine Ideal.sum_mem _ fun l _ => ?_
      rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ih i l).1) ?_
      rw [pow_succ J k]
      exact Ideal.mul_mem_mul (ih i l).2 (hM l j)

variable (J : Ideal K) (N : ℕ) (hN : N ≠ 0)

def rM : Matrix ι ι (DualNumber (K ⧸ J ^ N)) →ₐ[K] Matrix ι ι (K ⧸ J) :=
  (red (J ^ N) J (Ideal.pow_le_self hN)).mapMatrix

def B : Subalgebra K (Matrix ι ι (DualNumber (K ⧸ J ^ N))) := Subalgebra.comap (rM ι J N hN) ⊥

theorem mem_B {M : Matrix ι ι (DualNumber (K ⧸ J ^ N))} :
    M ∈ B ι J N hN ↔ ∃ a : K, algebraMap K _ a = rM ι J N hN M := by
  rw [B, Subalgebra.mem_comap, Algebra.mem_bot]; rfl

def π (i0 : ι) : B ι J N hN →ₐ[K] K ⧸ J where
  toFun M := rM ι J N hN (M : Matrix ι ι (DualNumber (K ⧸ J ^ N))) i0 i0
  map_one' := by simp
  map_mul' x y := by
    obtain ⟨a, ha⟩ := (mem_B ι J N hN).1 x.2
    obtain ⟨b, hb⟩ := (mem_B ι J N hN).1 y.2
    show rM ι J N hN ((x : Matrix ι ι (DualNumber (K ⧸ J ^ N))) * y) i0 i0 =
      rM ι J N hN (x : Matrix ι ι (DualNumber (K ⧸ J ^ N))) i0 i0 * rM ι J N hN (y : Matrix ι ι (DualNumber (K ⧸ J ^ N))) i0 i0
    rw [map_mul, ← ha, ← hb, ← map_mul]
    simp [Matrix.algebraMap_matrix_apply]
  map_zero' := by simp
  map_add' x y := by simp
  commutes' a := by
    simp only [Subalgebra.coe_algebraMap, AlgHom.commutes, Matrix.algebraMap_matrix_apply, if_true]

theorem π_eq_zero_imp (i0 : ι) (b : B ι J N hN) (hb : π ι J N hN i0 b = 0) :
    ∀ i j, ((b : Matrix ι ι (DualNumber (K ⧸ J ^ N))) i j).fst ∈ J.map (Ideal.Quotient.mk (J ^ N)) := by
  obtain ⟨a, ha⟩ := (mem_B ι J N hN).1 b.2
  have h0 : algebraMap K (K ⧸ J) a = 0 := by
    have := hb
    simp only [π, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← ha,
      Matrix.algebraMap_matrix_apply, if_true] at this
    exact this
  intro i j
  have hij : rM ι J N hN (b : Matrix ι ι (DualNumber (K ⧸ J ^ N))) i j = 0 := by
    rw [← ha, Matrix.algebraMap_matrix_apply]
    have h0' : Ideal.Quotient.mk J a = 0 := by rw [← Ideal.Quotient.algebraMap_eq]; exact h0
    split_ifs <;> simp [h0']
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((b : Matrix ι ι (DualNumber (K ⧸ J ^ N))) i j).fst
  have hy' : Ideal.Quotient.mk J y = 0 := by
    rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_self hN), hy]
    simpa [rM, AlgHom.mapMatrix_apply, Matrix.map_apply, red_apply] using hij
  rw [← hy]
  exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 hy')

theorem nil (i0 : ι) (b : B ι J N hN) (hb : π ι J N hN i0 b = 0) : IsNilpotent b := by
  refine ⟨N + 1, ?_⟩
  have hJ : (J.map (Ideal.Quotient.mk (J ^ N))) ^ N = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have h := pow_entries ι _ _ (π_eq_zero_imp ι J N hN i0 b hb) N
  apply Subtype.ext
  simp only [SubmonoidClass.coe_pow, ZeroMemClass.coe_zero]
  ext i j
  · have := (h i j).1
    rw [pow_succ, hJ, Submodule.bot_mul, Ideal.mem_bot] at this
    simpa using this
  · have := (h i j).2
    rw [hJ, Ideal.mem_bot] at this
    simpa using this

theorem smul_eq_zero (r : K) (hr : r ∈ J ^ N) (b : B ι J N hN) : r • b = 0 := by
  have h0 : Ideal.Quotient.mk (J ^ N) r = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hr
  apply Subtype.ext
  ext i j
  · simp only [Subalgebra.coe_smul, Matrix.smul_apply, TrivSqZeroExt.fst_smul]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, h0, zero_mul]
    simp
  · simp only [Subalgebra.coe_smul, Matrix.smul_apply, TrivSqZeroExt.snd_smul]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, h0, zero_mul]
    simp

theorem fg_span [IsNoetherianRing K] (s : Set (B ι J N hN)) : (Submodule.span K s).FG := by
  have : IsNoetherian K (DualNumber (K ⧸ J ^ N)) :=
    inferInstanceAs (IsNoetherian K ((K ⧸ J ^ N) × (K ⧸ J ^ N)))
  have : IsNoetherian K (Matrix ι ι (DualNumber (K ⧸ J ^ N))) :=
    inferInstanceAs (IsNoetherian K (ι → ι → DualNumber (K ⧸ J ^ N)))
  have : IsNoetherian K (B ι J N hN) :=
    inferInstanceAs (IsNoetherian K (Subalgebra.toSubmodule (B ι J N hN)))
  exact IsNoetherian.noetherian _

end

section
variable {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Monoid G]
  (J : Ideal K) (N : ℕ) (hN : N ≠ 0)

theorem rM_mapMatrix_apply (M : Matrix ι ι (DualNumber K)) (i j : ι) :
    rM ι J N hN ((qd (J ^ N)).mapMatrix M) i j = Ideal.Quotient.mk J (M i j).fst := by
  simp [rM, AlgHom.mapMatrix_apply, Matrix.map_apply, reduction_dualQuotient]

theorem rM_mapMatrix_eq_one (M : Matrix ι ι (DualNumber K)) (hM : ∀ i k, ((M - 1) i k).fst ∈ J) :
    rM ι J N hN ((qd (J ^ N)).mapMatrix M) = 1 := by
  ext i k
  rw [rM_mapMatrix_apply]
  have h1 : (1 : Matrix ι ι (K ⧸ J)) i k = Ideal.Quotient.mk J ((1 : Matrix ι ι (DualNumber K)) i k).fst := by
    by_cases h : i = k <;> simp [Matrix.one_apply, h]
  rw [h1]
  have := hM i k
  rw [Matrix.sub_apply, TrivSqZeroExt.fst_sub] at this
  exact Ideal.Quotient.eq.2 this

theorem mapMatrix_dualQuotient_mem (M : Matrix ι ι (DualNumber K)) (hM : ∀ i k, ((M - 1) i k).fst ∈ J) :
    (qd (J ^ N)).mapMatrix M ∈ B ι J N hN := by
  rw [mem_B]
  exact ⟨1, by rw [map_one, rM_mapMatrix_eq_one J N hN M hM]⟩

def lift (ρ : G →* Matrix ι ι (DualNumber K)) (hres : ∀ g i k, ((ρ g - 1) i k).fst ∈ J) :
    G →* B ι J N hN where
  toFun g := ⟨(qd (J ^ N)).mapMatrix (ρ g), mapMatrix_dualQuotient_mem J N hN _ (hres g)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

theorem lift_coe (ρ : G →* Matrix ι ι (DualNumber K)) (hres : ∀ g i k, ((ρ g - 1) i k).fst ∈ J) (g : G) :
    ((lift J N hN ρ hres g : B ι J N hN) : Matrix ι ι (DualNumber (K ⧸ J ^ N))) = (qd (J ^ N)).mapMatrix (ρ g) :=
  rfl

theorem π_lift (ρ : G →* Matrix ι ι (DualNumber K)) (hres : ∀ g i k, ((ρ g - 1) i k).fst ∈ J) (i0 : ι) (g : G) :
    π ι J N hN i0 (lift J N hN ρ hres g) = 1 := by
  show rM ι J N hN ((lift J N hN ρ hres g : B ι J N hN) : Matrix ι ι (DualNumber (K ⧸ J ^ N))) i0 i0 = 1
  rw [lift_coe, rM_mapMatrix_eq_one J N hN _ (hres g), Matrix.one_apply_eq]

theorem lift_eq (ρ : G →* Matrix ι ι (DualNumber K)) (hres : ∀ g i k, ((ρ g - 1) i k).fst ∈ J) {g g' : G}
    (h : lift J N hN ρ hres g = lift J N hN ρ hres g') (i k : ι) :
    (ρ g i k - ρ g' i k).fst ∈ J ^ N ∧ (ρ g i k - ρ g' i k).snd ∈ J ^ N := by
  have h' := congrArg (fun x : B ι J N hN => (x : Matrix ι ι (DualNumber (K ⧸ J ^ N))) i k) h
  simp only [lift_coe, AlgHom.mapMatrix_apply, Matrix.map_apply] at h'
  have e1 : Ideal.Quotient.mk (J ^ N) (ρ g i k).fst = Ideal.Quotient.mk (J ^ N) (ρ g' i k).fst := by
    rw [← dualQuotient_fst, ← dualQuotient_fst]; exact congrArg TrivSqZeroExt.fst h'
  have e2 : Ideal.Quotient.mk (J ^ N) (ρ g i k).snd = Ideal.Quotient.mk (J ^ N) (ρ g' i k).snd := by
    rw [← dualQuotient_snd, ← dualQuotient_snd]; exact congrArg TrivSqZeroExt.snd h'
  rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub]
  exact ⟨Ideal.Quotient.eq.1 e1, Ideal.Quotient.eq.1 e2⟩

end

end ArtinAllFieldsProofs.DualLiftContinuity
