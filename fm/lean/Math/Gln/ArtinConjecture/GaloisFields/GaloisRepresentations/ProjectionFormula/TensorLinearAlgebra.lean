import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions

set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Kronecker

noncomputable section
namespace ArtinGaloisProofs.WeilDeligneProjectionFormula

theorem top_iff {ι : Type} {n : ℕ} {m : ι → ℕ} (A : ∀ i, Matrix (Fin n) (Fin (m i)) ℂ) :
    (⨆ i, LinearMap.range (A i).mulVecLin) = ⊤ ↔ ∀ c : Fin n → ℂ, (∀ i, c ᵥ* A i = 0) → c = 0 := by
  refine ⟨fun h c hc => ?_, fun h => ?_⟩
  · have hle : (⨆ i, LinearMap.range (A i).mulVecLin) ≤ LinearMap.ker (dotProductEquiv ℂ (Fin n) c) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨z, rfl⟩
      simp [Matrix.dotProduct_mulVec, hc i]
    rw [h, top_le_iff, LinearMap.ker_eq_top] at hle
    exact (dotProductEquiv ℂ (Fin n)).injective (hle.trans (map_zero _).symm)
  · by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (Fin n)).surjective f
    refine hf ?_
    rw [h c fun i => funext fun k => ?_, map_zero]
    have := hle (Submodule.mem_iSup_of_mem i ⟨Pi.single k 1, rfl⟩)
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, dotProductEquiv_apply_apply, Matrix.dotProduct_mulVec,
      dotProduct_single, mul_one] at this
    exact this

theorem iSup_range_eq_top_iff_vecMul {ι T : Type} {n : ℕ} {m : ι → ℕ} (B : ∀ i, T → Matrix (Fin n) (Fin (m i)) ℂ) :
    (⨆ i, ⨆ w, LinearMap.range (B i w).mulVecLin) = ⊤ ↔ ∀ c : Fin n → ℂ, (∀ i w, c ᵥ* B i w = 0) → c = 0 := by
  have := top_iff (m := fun p : ι × T => m p.1) fun p : ι × T => B p.1 p.2
  rw [iSup_prod] at this
  rw [this]
  simp [Prod.forall]

def tv {n m : ℕ} (a : Fin n → ℂ) (b : Fin m → ℂ) : Fin n × Fin m → ℂ := fun p => a p.1 * b p.2

theorem kronecker_mulVec_tensor_vector {n m n' m' : ℕ} (X : Matrix (Fin n') (Fin n) ℂ) (Y : Matrix (Fin m') (Fin m) ℂ) (a : Fin n → ℂ)
    (b : Fin m → ℂ) : (X ⊗ₖ Y) *ᵥ tv a b = tv (X *ᵥ a) (Y *ᵥ b) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, tv, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem single_eq_tensor_vector {n m : ℕ} (p : Fin n × Fin m) :
    (Pi.single p 1 : Fin n × Fin m → ℂ) = tv (Pi.single p.1 1) (Pi.single p.2 1) := by
  funext q
  obtain ⟨i, j⟩ := q
  obtain ⟨i', j'⟩ := p
  by_cases h : i = i' <;> by_cases h' : j = j' <;> simp [tv, h, h']

theorem km {a b a' b' a'' b'' p : Type} [Fintype a'] [Fintype b'] [Fintype a''] [Fintype b''] (A : Matrix a a' ℂ)
    (B : Matrix b b' ℂ) (C : Matrix a' a'' ℂ) (D : Matrix b' b'' ℂ) (X : Matrix (a'' × b'') p ℂ) :
    (A ⊗ₖ B) * ((C ⊗ₖ D) * X) = ((A * C) ⊗ₖ (B * D)) * X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

theorem vecMul_kronecker {n m n' m' : ℕ} (c : Fin n × Fin m → ℂ) (A : Matrix (Fin n) (Fin n') ℂ) (B : Matrix (Fin m) (Fin m') ℂ) :
    c ᵥ* (A ⊗ₖ B) = fun p => (Aᵀ * Matrix.of (fun i j => c (i, j)) * B) p.1 p.2 := by
  funext p
  simp only [Matrix.vecMul, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

structure TM {x : LF} {n m l : ℕ} (V : WD x n) (V' : WD x m) (U : WD x l) (T : Matrix (Fin l) (Fin n × Fin m) ℂ)
    (S : Matrix (Fin n × Fin m) (Fin l) ℂ) : Prop where
  ts : T * S = 1
  st : S * T = 1
  hN : U.N * T = T * (V.N ⊗ₖ (1 : Mat m) + (1 : Mat n) ⊗ₖ V'.N)
  hr : ∀ w, U.ρ w * T = T * (V.ρ w ⊗ₖ V'.ρ w)

section
variable {x : LF} {n m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l}

theorem TM.sN {T : Matrix (Fin l) (Fin n × Fin m) ℂ} {S} (h : TM V V' U T S) :
    S * U.N = (V.N ⊗ₖ (1 : Mat m) + (1 : Mat n) ⊗ₖ V'.N) * S := by
  calc S * U.N = S * (U.N * T) * S := by simp [Matrix.mul_assoc, h.ts]
    _ = _ := by rw [h.hN, ← Matrix.mul_assoc, h.st, Matrix.one_mul]

theorem TM.sr {T : Matrix (Fin l) (Fin n × Fin m) ℂ} {S} (h : TM V V' U T S) (w : x.W) :
    S * U.ρ w = (V.ρ w ⊗ₖ V'.ρ w) * S := by
  calc S * U.ρ w = S * (U.ρ w * T) * S := by simp [Matrix.mul_assoc, h.ts]
    _ = _ := by rw [h.hr, ← Matrix.mul_assoc, h.st, Matrix.one_mul]

theorem exists_tensor_matrices_of_isTensor (h : V.IsTensorProductWD V' U) : l = n * m ∧ ∃ T S, TM V V' U T S := by
  obtain ⟨hl, t, hs, he⟩ := h
  refine ⟨hl, ?_⟩
  let T : Matrix (Fin l) (Fin n × Fin m) ℂ := Matrix.of fun c p => t (Pi.single p.1 1) (Pi.single p.2 1) c
  have key : ∀ a b, t a b = T *ᵥ tv a b := fun a b => by
    conv_lhs => rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]
    funext c
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, tv, Fintype.sum_prod_type, T, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsurj : Function.Surjective T.mulVec := by
    intro z
    have : z ∈ LinearMap.range T.mulVecLin := by
      have hz : z ∈ Submodule.span ℂ {c | ∃ a b, c = t a b} := by rw [hs]; exact Submodule.mem_top
      refine (Submodule.span_le (R := ℂ) (p := LinearMap.range T.mulVecLin)).2 ?_ hz
      rintro _ ⟨a, b, rfl⟩
      exact ⟨tv a b, (key a b).symm⟩
    exact this
  obtain ⟨S, hS⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hsurj
  refine ⟨T, S, hS, (Matrix.mul_eq_one_comm_of_equiv ((finCongr hl).trans finProdFinEquiv.symm)).1 hS, ?_, fun w => ?_⟩
  · refine Matrix.ext_of_mulVec_single fun p => ?_
    rw [single_eq_tensor_vector, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← key, (he _ _).1, Matrix.add_mulVec, Matrix.mulVec_add, kronecker_mulVec_tensor_vector,
      kronecker_mulVec_tensor_vector, Matrix.one_mulVec, Matrix.one_mulVec, key, key]
  · refine Matrix.ext_of_mulVec_single fun p => ?_
    rw [single_eq_tensor_vector, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← key, (he _ _).2 w, kronecker_mulVec_tensor_vector, key]

theorem isTensor_of_tensor_matrices {T : Matrix (Fin l) (Fin n × Fin m) ℂ} {S} (hl : l = n * m) (h : TM V V' U T S) : V.IsTensorProductWD V' U := by
  refine ⟨hl, LinearMap.mk₂ ℂ (fun a b => T *ᵥ tv a b) ?_ ?_ ?_ ?_, ?_, fun a b => ?_⟩
  · intro a a' b; rw [← Matrix.mulVec_add]; congr 1; funext p; simp [tv, add_mul]
  · intro r a b; rw [← Matrix.mulVec_smul]; congr 1; funext p; simp [tv, mul_assoc]
  · intro a b b'; rw [← Matrix.mulVec_add]; congr 1; funext p; simp [tv, mul_add]
  · intro r a b; rw [← Matrix.mulVec_smul]; congr 1; funext p; simp [tv, mul_left_comm]
  · refine Submodule.eq_top_iff'.2 fun z => ?_
    have hz : z = T *ᵥ (S *ᵥ z) := by rw [Matrix.mulVec_mulVec, h.ts, Matrix.one_mulVec]
    rw [hz, pi_eq_sum_univ' (S *ᵥ z), Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single p.1 1, Pi.single p.2 1, ?_⟩)
    simp only [LinearMap.mk₂_apply]
    rw [single_eq_tensor_vector p]
  · refine ⟨?_, fun w => ?_⟩
    · simp only [LinearMap.mk₂_apply]
      rw [Matrix.mulVec_mulVec, h.hN, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, kronecker_mulVec_tensor_vector, kronecker_mulVec_tensor_vector,
        Matrix.one_mulVec, Matrix.one_mulVec]
    · simp only [LinearMap.mk₂_apply]
      rw [Matrix.mulVec_mulVec, h.hr, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensor_vector]

theorem vec_zero {T : Matrix (Fin l) (Fin n × Fin m) ℂ} {S} (h : TM V V' U T S) {c : Fin l → ℂ} (hc : c ᵥ* T = 0) :
    c = 0 := by
  rw [← Matrix.vecMul_one c, ← h.ts, ← Matrix.vecMul_vecMul, hc, Matrix.zero_vecMul]

end

theorem cancel {n m l p : ℕ} {T : Matrix (Fin p) (Fin n × Fin m) ℂ} {S : Matrix (Fin n × Fin m) (Fin p) ℂ}
    {c : Fin l → ℂ} {A : Matrix (Fin l) (Fin n × Fin m) ℂ} (hst : S * T = 1) (h : c ᵥ* (A * S) = 0) : c ᵥ* A = 0 := by
  rw [← Matrix.mul_one A, ← hst, ← Matrix.mul_assoc, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]

theorem dist {x : LF} {ι : Type} [Fintype ι] {d e : ι → ℕ} {n c n₁ : ℕ} {V : ∀ i, WD x (d i)} {U : WD x n}
    {C : WD x c} {V₁ : ∀ i, WD x (e i)} {U₁ : WD x n₁} (h : WD.IsSum V 0 U) (hV : ∀ i, (V i).IsTensorProductWD C (V₁ i))
    (hU : U.IsTensorProductWD C U₁) : WD.IsSum V₁ 0 U₁ := by
  obtain ⟨hn, j, hs, hj⟩ := h
  obtain ⟨hl, T, S, hT⟩ := exists_tensor_matrices_of_isTensor hU
  choose hli Ti Si hTi using fun i => exists_tensor_matrices_of_isTensor (hV i)
  refine ⟨?_, fun i => T * (j i ⊗ₖ (1 : Mat c)) * Si i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [hl, hn, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (hli i).symm
  · refine (top_iff _).2 fun z hz => vec_zero hT ?_
    have h0 := (top_iff _).1 hs
    funext p
    refine congrFun (h0 (fun a => (z ᵥ* T) (a, p.2)) fun i => funext fun k => ?_) p.1
    have h1 := cancel (hTi i).st (hz i)
    rw [← Matrix.vecMul_vecMul, vecMul_kronecker] at h1
    have h2 := congrFun h1 (k, p.2)
    simp only [Matrix.mul_one, Pi.zero_apply] at h2
    rw [Pi.zero_apply, ← h2]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT.hN]
    simp only [Matrix.mul_assoc, (hTi i).sN, Matrix.add_mul, Matrix.mul_add, km, (hj i).1, Matrix.one_mul, Matrix.mul_one]
  · have hw : U.ρ w * j i = j i * (V i).ρ w := by have := (hj i).2 w; simpa [nrm] using this
    have : U₁.ρ w * (T * (j i ⊗ₖ (1 : Mat c)) * Si i) = T * (j i ⊗ₖ (1 : Mat c)) * Si i * (V₁ i).ρ w := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT.hr]
      simp only [Matrix.mul_assoc, (hTi i).sr, km, hw, Matrix.one_mul, Matrix.mul_one]
    simpa [nrm] using this

theorem assoc {x : LF} {a b c l₁ l₂ l : ℕ} {A : WD x a} {B : WD x b} {C : WD x c} {E : WD x l₁} {D : WD x l₂}
    {Z : WD x l} (h1 : A.IsTensorProductWD B E) (h2 : B.IsTensorProductWD C D) (h3 : E.IsTensorProductWD C Z) : A.IsTensorProductWD D Z := by
  obtain ⟨e1, T1, S1, H1⟩ := exists_tensor_matrices_of_isTensor h1
  obtain ⟨e2, T2, S2, H2⟩ := exists_tensor_matrices_of_isTensor h2
  obtain ⟨e3, T3, S3, H3⟩ := exists_tensor_matrices_of_isTensor h3
  let σ := Equiv.prodAssoc (Fin a) (Fin b) (Fin c)
  refine isTensor_of_tensor_matrices (T := (T3 * (T1 ⊗ₖ (1 : Mat c))).submatrix id σ.symm * ((1 : Mat a) ⊗ₖ S2))
    (S := ((1 : Mat a) ⊗ₖ T2) * ((S1 ⊗ₖ (1 : Mat c)) * S3).submatrix σ.symm id) (by rw [e3, e1, e2, mul_assoc]) ?_
  have ka : ∀ (A : Mat a) (B : Mat b) (C : Mat c), ((A ⊗ₖ B) ⊗ₖ C).submatrix σ.symm σ.symm = A ⊗ₖ (B ⊗ₖ C) :=
    fun A B C => by ext i k; simp [σ, Equiv.prodAssoc, mul_assoc]
  refine ⟨?_, ?_, ?_, fun w => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ ((1 : Mat a) ⊗ₖ T2), ← Matrix.mul_kronecker_mul, Matrix.one_mul, H2.st,
      Matrix.one_kronecker_one, Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ S3,
      ← Matrix.mul_kronecker_mul, H1.ts, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, H3.ts,
      Matrix.submatrix_id_id]
  · have q : ((S1 ⊗ₖ (1 : Mat c)) * S3) * (T3 * (T1 ⊗ₖ (1 : Mat c))) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc S3, H3.st, Matrix.one_mul, ← Matrix.mul_kronecker_mul, H1.st, Matrix.one_mul,
        Matrix.one_kronecker_one]
    have q' := Matrix.submatrix_mul ((S1 ⊗ₖ (1 : Mat c)) * S3) (T3 * (T1 ⊗ₖ (1 : Mat c))) σ.symm id σ.symm Function.bijective_id
    rw [q, Matrix.submatrix_one_equiv] at q'
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (((S1 ⊗ₖ (1 : Mat c)) * S3).submatrix σ.symm id), ← q', Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, H2.ts, Matrix.one_mul, Matrix.one_kronecker_one]
  · have q : Z.N * (T3 * (T1 ⊗ₖ (1 : Mat c))) = T3 * (T1 ⊗ₖ (1 : Mat c)) *
        ((A.N ⊗ₖ (1 : Mat b)) ⊗ₖ (1 : Mat c) + ((1 : Mat a) ⊗ₖ B.N) ⊗ₖ (1 : Mat c) + ((1 : Mat a) ⊗ₖ (1 : Mat b)) ⊗ₖ C.N) := by
      rw [← Matrix.mul_assoc, H3.hN]
      simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_kronecker_one, H1.hN, Matrix.add_kronecker]
    rw [← Matrix.mul_assoc, show Z.N = Z.N.submatrix id id from (Matrix.submatrix_id_id _).symm,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, q, ← Matrix.submatrix_mul_equiv _ _ _ σ.symm]
    simp only [Matrix.submatrix_add, Pi.add_apply, ka]
    simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, H2.sN, Matrix.one_kronecker_one, Matrix.kronecker_add,
      add_assoc]
  · have q : Z.ρ w * (T3 * (T1 ⊗ₖ (1 : Mat c))) = T3 * (T1 ⊗ₖ (1 : Mat c)) * ((A.ρ w ⊗ₖ B.ρ w) ⊗ₖ C.ρ w) := by
      rw [← Matrix.mul_assoc, H3.hr]
      simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, H1.hr]
    rw [← Matrix.mul_assoc, show Z.ρ w = (Z.ρ w).submatrix id id from (Matrix.submatrix_id_id _).symm,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, q, ← Matrix.submatrix_mul_equiv _ _ _ σ.symm, ka]
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, H2.sr]

end ArtinGaloisProofs.WeilDeligneProjectionFormula
end
