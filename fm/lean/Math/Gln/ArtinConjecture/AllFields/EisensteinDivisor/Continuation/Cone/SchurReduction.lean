import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Defs
namespace ArtinAllFields.EisensteinContinuation₃.ConeAux
open Matrix TrivSqZeroExt
variable {Λ K U n n' n'' : Type} [CommRing Λ] [CommRing K] [Fintype n] [Fintype n'] [Fintype n'']

section chio
variable {m : ℕ} (i j : Fin (m + 1)) (B D : Matrix (Fin (m + 1)) (Fin (m + 1)) K)

def mix : Matrix (Fin m) (Fin m) K :=
  of fun k l => B i j * D (i.succAbove k) (j.succAbove l) - B (i.succAbove k) j * D i (j.succAbove l)
def colE : Matrix (Fin (m + 1)) (Fin m) K :=
  of fun k l => (if k = j.succAbove l then B i j else 0) - if k = j then B i (j.succAbove l) else 0
def pivotEliminationMatrix : Matrix (Fin m) (Fin (m + 1)) K :=
  of fun k l => (if l = i.succAbove k then B i j else 0) - if l = i then B (i.succAbove k) j else 0
variable (K) in
def incl : Matrix (Fin (m + 1)) (Fin m) K := of fun k l => if k = i.succAbove l then 1 else 0

theorem mul_colE : B * colE i j B = incl K i * mix i j B B := by
  ext k l
  induction k using i.succAboveCases <;> simp [mul_apply, colE, incl, mix, mul_sub] <;> ring

theorem mul_colE' : D * colE i j B + B * colE i j D = incl K i * (mix i j B D + mix i j D B) := by
  ext k l
  induction k using i.succAboveCases <;> simp [mul_apply, colE, incl, mix, mul_sub] <;> ring

theorem pivotEliminationMatrix_mul : pivotEliminationMatrix i j B * B = mix i j B B * (incl K j)ᵀ := by
  ext k l
  induction l using j.succAboveCases <;> simp [mul_apply, pivotEliminationMatrix, incl, mix, sub_mul] <;> ring

theorem pivotEliminationMatrix_mul_incl : pivotEliminationMatrix i j B * incl K i = B i j • 1 := by
  ext k l
  simp [mul_apply, pivotEliminationMatrix, incl, one_apply, @eq_comm _ l k]

theorem incl_colE : (incl K j)ᵀ * colE i j B = B i j • 1 := by
  ext k l
  simp [mul_apply, colE, incl, one_apply]

theorem colE_incl : colE i j B * (incl K j)ᵀ = B i j • 1 - single j i 1 * B := by
  ext k l
  induction k using j.succAboveCases <;> induction l using j.succAboveCases <;>
    simp [mul_apply, colE, incl, one_apply, single_apply]

theorem incl_mul_pivotEliminationMatrix : incl K i * pivotEliminationMatrix i j B = B i j • 1 - B * single j i 1 := by
  ext k l
  induction k using i.succAboveCases <;> induction l using i.succAboveCases <;>
    simp [mul_apply, pivotEliminationMatrix, incl, one_apply, single_apply, eq_comm]

theorem det_mix : (-1) ^ (i + j : ℕ) * B i j * (mix i j B B).det = B i j ^ m * B.det := by
  have := det_eq_of_forall_row_eq_smul_add_const
    (A := of fun k l => (if k = i then 1 else B i j) * B k l)
    (B := of fun k l => if k = i then B i l else B i j * B k l - B k j * B i l)
    (fun k => if k = i then 0 else B k j) i (by simp) fun k l => by by_cases h : k = i <;> simp [h]
  rw [det_mul_column, det_succ_column (of _) j, i.prod_univ_succAbove, i.sum_univ_succAbove] at this
  simpa [mul_comm (B (i.succAbove _) j) (B i j), submatrix, mix] using this.symm

theorem map_mix (f : K →+* Λ) : (mix i j B D).map f = mix i j (B.map f) (D.map f) := by ext; simp [mix]
theorem map_colE (f : K →+* Λ) : (colE i j B).map f = colE i j (B.map f) := by ext; simp [colE, apply_ite f]
theorem map_pivotEliminationMatrix (f : K →+* Λ) : (pivotEliminationMatrix i j B).map f = pivotEliminationMatrix i j (B.map f) := by ext; simp [pivotEliminationMatrix, apply_ite f]

def IsVersalPair (Z : K → Prop) (B : Matrix n n K) (D : U → Matrix n n K) : Prop :=
  ∀ C : Matrix n n K, C * B = 0 → B * C = 0 → (∀ a, Z (trace (C * D a))) → C = 0

theorem IsVersalPair.step {Z : K → Prop} {D : U → _} (h : IsVersalPair Z B D) (t : K) (reg : ∀ x, t * B i j * x = 0 → x = 0)
    (hZ : ∀ x, Z x → Z (t * B i j * x)) :
    IsVersalPair Z (mix i j B B) fun a => mix i j B (D a) + mix i j (D a) B := by
  intro C h1 h2 h3
  have e1 : C * pivotEliminationMatrix i j B * B = 0 := by rw [Matrix.mul_assoc, pivotEliminationMatrix_mul, ← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have := h (t • (colE i j B * (C * pivotEliminationMatrix i j B))) (by rw [Matrix.smul_mul, Matrix.mul_assoc, e1]; simp)
    (by rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_colE, Matrix.mul_assoc, ← Matrix.mul_assoc _ C, h2]; simp)
    fun a => by
      rw [Matrix.smul_mul, trace_smul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
        eq_sub_of_add_eq (mul_colE' i j B (D a)), Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1,
        Matrix.mul_assoc C, pivotEliminationMatrix_mul_incl]
      simpa [mul_assoc] using hZ _ (h3 a)
  have e : (incl K j)ᵀ * (t • (colE i j B * (C * pivotEliminationMatrix i j B))) * incl K i = 0 := by simp [this]
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, incl_colE, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, pivotEliminationMatrix_mul_incl] at e
  ext k l
  have e : t * (B i j * (B i j * C k l)) = 0 := by simpa using congrFun₂ e k l
  exact reg _ (reg _ (by linear_combination t * e))

end chio

def dual (B B' : Matrix n n K) : Matrix n n (DualNumber K) := of fun i j => inl (B i j) + inr (B' i j)

theorem versal_iff {z : Λ →+* K} {der : U → Derivation ℤ Λ Λ} {B B' : Matrix n n Λ} : Versal z der B B' ↔
    IsVersalPair (fun x => x.snd = 0) (dual (B.map z) (B'.map z)) fun a => dual ((B.map (der a)).map z) ((B'.map (der a)).map z) := by
  have mul (A A' C C' : Matrix n n K) : dual A A' * dual C C' = dual (A * C) (A * C' + A' * C) := by
    ext <;> simp [dual, mul_apply, fst_sum, snd_sum, Finset.sum_add_distrib]
  have zero (A A' : Matrix n n K) : dual A A' = 0 ↔ A = 0 ∧ A' = 0 := by
    simp [← Matrix.ext_iff, dual, TrivSqZeroExt.ext_iff, forall_and]
  have tr (A A' : Matrix n n K) : (trace (dual A A')).snd = trace A' := by simp [trace, dual, snd_sum]
  have sur : Function.Surjective fun C : Matrix n n K × Matrix n n K => dual C.2 C.1 := fun C =>
    ⟨(C.map snd, C.map fst), by ext <;> simp [dual]⟩
  rw [IsVersalPair, sur.forall, Prod.forall]
  refine forall₂_congr fun C C' => ?_
  simp only [mul, zero, tr, and_imp, and_comm (a := C = 0), add_comm]
  exact imp_congr_right fun _ => imp.swap

def Carry (𝔶 : Ideal Λ) (B B₁ : Matrix n n Λ) (C C₁ : Matrix n' n' Λ) : Prop :=
  ∃ (E : Matrix n n' Λ) (F : Matrix n' n Λ) (s : Λ), s ∉ 𝔶 ∧ ∀ (D : Type) [CommRing D] (ψ : Λ →+* D),
    (∀ b, B.map ψ *ᵥ b = 0 → ∃ b', C.map ψ *ᵥ b' = 0 ∧ E.map ψ *ᵥ b' = ψ s • b) ∧
    ∀ c, c ᵥ* B₁.map ψ = 0 → ∃ c', c' ᵥ* C₁.map ψ = 0 ∧ c' ᵥ* F.map ψ = ψ s • c

variable {S : Eis Λ U} {𝔶 : Ideal Λ}

theorem q_mem (h : (S.p : Λ) ∈ 𝔶) : (S.q : Λ) ∈ 𝔶 := by
  obtain ⟨e, he⟩ := S.pow
  rw [he, Nat.cast_pow, pow_succ]
  exact 𝔶.mul_mem_left _ h

theorem J_le : S.J ≤ 𝔶 ↔ (S.p : Λ) ∈ 𝔶 ∧ S.L ∈ 𝔶 ∧ S.L' ∈ 𝔶 := by
  simp [Eis.J, Ideal.span_le, Set.insert_subset_iff]

variable [pr : 𝔶.IsPrime]

theorem Carry.trans {B B₁ : Matrix n n Λ} {C C₁ : Matrix n' n' Λ} {A A₁ : Matrix n'' n'' Λ}
    (h : Carry 𝔶 B B₁ C C₁) (h' : Carry 𝔶 C C₁ A A₁) : Carry 𝔶 B B₁ A A₁ := by
  obtain ⟨E, F, s, hs, h⟩ := h
  obtain ⟨E', F', s', hs', h'⟩ := h'
  refine ⟨E * E', F' * F, s' * s, pr.mul_notMem hs' hs, fun D _ ψ => ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · obtain ⟨b₁, hb, e⟩ := (h D ψ).1 b hb
    obtain ⟨b₂, hb, e'⟩ := (h' D ψ).1 b₁ hb
    exact ⟨b₂, hb, by rw [Matrix.map_mul, ← mulVec_mulVec, e', mulVec_smul, e, smul_smul, map_mul]⟩
  · obtain ⟨b₁, hb, e⟩ := (h D ψ).2 b hb
    obtain ⟨b₂, hb, e'⟩ := (h' D ψ).2 b₁ hb
    exact ⟨b₂, hb, by rw [Matrix.map_mul, ← vecMul_vecMul, e', smul_vecMul, e, smul_smul, map_mul]⟩

theorem carry_mix {m : ℕ} {B B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) Λ} {i j} (h : B i j ∉ 𝔶) (h₁ : B₁ i j ∉ 𝔶) :
    Carry 𝔶 B B₁ (mix i j B B) (mix i j B₁ B₁) := by
  refine ⟨B₁ i j • colE i j B, B i j • pivotEliminationMatrix i j B₁, _, pr.mul_notMem h₁ h, fun D _ ψ =>
    ⟨fun b hb => ⟨(incl D j)ᵀ *ᵥ b, ?_, ?_⟩, fun b hb => ⟨b ᵥ* incl D i, ?_, ?_⟩⟩⟩
  · rw [map_mix, mulVec_mulVec, ← pivotEliminationMatrix_mul, ← mulVec_mulVec, hb, mulVec_zero]
  · rw [Matrix.map_smulₛₗ ψ ψ _ (map_mul ψ _), smul_mulVec, map_colE, mulVec_mulVec, colE_incl, sub_mulVec, ← mulVec_mulVec, hb]
    simp [smul_mulVec, smul_smul]
  · rw [map_mix, vecMul_vecMul, ← mul_colE, ← vecMul_vecMul, hb, zero_vecMul]
  · rw [Matrix.map_smulₛₗ ψ ψ _ (map_mul ψ _), vecMul_smul, map_pivotEliminationMatrix, vecMul_vecMul, incl_mul_pivotEliminationMatrix, vecMul_sub, ← vecMul_vecMul, hb]
    simp [vecMul_smul, smul_smul, mul_comm]

theorem versal_mix [IsDomain K] {z : Λ →+* K} {der : U → Derivation ℤ Λ Λ} {m q : ℕ}
    {B B' : Matrix (Fin (m + 1)) (Fin (m + 1)) Λ} (h : Versal z der B B') {i j} (u : z (B i j) ≠ 0) (hq : (q : K) = 0) :
    Versal z der (mix i j B B) (mix i j B B' + mix i j B' B + (q : Λ) • mix i j B' B') := by
  rw [versal_iff] at h ⊢
  have e : (inl (z (B i j)) - inr (z (B' i j))) * dual (B.map z) (B'.map z) i j = inl (z (B i j) ^ 2) := by
    ext <;> simp [dual] <;> ring
  convert h.step i j _ (inl (z (B i j)) - inr (z (B' i j))) (by rw [e]; simp +contextual [TrivSqZeroExt.ext_iff, u])
    (by rw [e]; simp +contextual) using 1
  · ext <;> simp [dual, mix, hq]; ring
  · ext <;> simp [dual, mix, hq] <;> ring

theorem presents_step {m : ℕ} {B B' : Matrix (Fin (m + 1)) (Fin (m + 1)) Λ} (h : S.Presents 𝔶 B B') {i j}
    (u : B i j ∉ 𝔶) : ∃ C C' : Matrix (Fin m) (Fin m) Λ, S.Presents 𝔶 C C' ∧ Carry 𝔶 B (B + S.q • B') C (C + S.q • C') := by
  have hq := q_mem (J_le.1 h.le).1
  have u₁ : (B + S.q • B') i j ∉ 𝔶 := by
    rwa [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, Ideal.add_mem_iff_left _ (𝔶.mul_mem_right _ hq)]
  have u0 := mt Ideal.Quotient.eq_zero_iff_mem.1 u
  have e : mix i j B B + S.q • (mix i j B B' + mix i j B' B + (S.q : Λ) • mix i j B' B') =
      mix i j (B + S.q • B') (B + S.q • B') := by
    ext; simp only [mix, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]; ring
  have det {A : Matrix _ _ Λ} {L} (u : A i j ∉ 𝔶) : (∃ s ∉ 𝔶, ∃ s' ∉ 𝔶, s * A.det = s' * L) →
      ∃ s ∉ 𝔶, ∃ s' ∉ 𝔶, s * (mix i j A A).det = s' * L := fun ⟨s, hs, s', hs', e⟩ =>
    ⟨s * ((-1) ^ (i + j : ℕ) * A i j), pr.mul_notMem hs (pr.mul_notMem (mt (pr.mem_of_pow_mem _)
      (by simpa using pr.one_notMem)) u), A i j ^ m * s', pr.mul_notMem (mt (pr.mem_of_pow_mem _) u) hs',
      by linear_combination s * det_mix i j A + A i j ^ m * e⟩
  refine ⟨_, _, ⟨h.noeth, h.smooth, h.le, det u h.det₂, ?_,
    versal_mix (q := S.q) h.versal u0 (Ideal.Quotient.eq_zero_iff_mem.2 hq), fun v hv li => ?_⟩, ?_⟩
  · rw [e]; exact det u₁ h.det₁
  · refine h.corank _ (fun k => ?_) (li.map' (colE i j (B.map (Ideal.Quotient.mk 𝔶))).mulVecLin
      (ker_mulVecLin_eq_bot_iff.2 fun w hw => ?_))
    · rw [Function.comp_apply, mulVecLin_apply, mulVec_mulVec, mul_colE, ← mulVec_mulVec, ← map_mix, hv, mulVec_zero]
    · simpa [incl_colE, smul_mulVec, u0] using congrArg ((incl _ j)ᵀ *ᵥ ·) hw
  · rw [e]; exact carry_mix u u₁

variable [DecidableEq n] [DecidableEq n'] {B B' : Matrix n n Λ}

theorem carry_equiv (B B₁ : Matrix n n Λ) (e : n' ≃ n) : Carry 𝔶 B B₁ (B.submatrix e e) (B₁.submatrix e e) := by
  refine ⟨submatrix 1 id e, submatrix 1 e id, 1, pr.one_notMem, fun D _ ψ => ⟨fun b hb => ⟨b ∘ e, ?_⟩, fun b hb => ⟨b ∘ e, ?_⟩⟩⟩
  · simp [← submatrix_map, submatrix_mulVec_equiv, Function.comp_assoc, hb]
  · simp [← submatrix_map, submatrix_vecMul_equiv, Function.comp_assoc, hb]

omit pr in
theorem presents_equiv (h : S.Presents 𝔶 B B') (e : n' ≃ n) : S.Presents 𝔶 (B.submatrix e e) (B'.submatrix e e) := by
  refine ⟨h.noeth, h.smooth, h.le, by simpa using h.det₂, ?_, ?_, fun v hv li => ?_⟩
  · have := h.det₁
    rwa [← det_submatrix_equiv_self e] at this
  · have key {K : Type} [CommRing K] {Z : K → Prop} {B : Matrix n n K} {D : U → _} (h : IsVersalPair Z B D) :
        IsVersalPair Z (B.submatrix e e) fun a => (D a).submatrix e e := by
      intro C
      obtain ⟨C, rfl⟩ : ∃ A : Matrix n n K, A.submatrix e e = C := ⟨C.submatrix e.symm e.symm, by simp⟩
      have zero (A : Matrix n n K) : A.submatrix e e = 0 ↔ A = 0 := (reindex e.symm e.symm).injective.eq_iff (b := 0)
      have tr (A : Matrix n n K) : trace (A.submatrix e e) = trace A := e.sum_comp fun i => A i i
      simpa only [submatrix_mul_equiv, zero, tr] using h C
    exact versal_iff.2 (key (versal_iff.1 h.versal))
  · refine h.corank _ (fun k => ?_) (li.map' _ (LinearEquiv.funCongrLeft _ _ e.symm).ker)
    have := hv k
    rw [← submatrix_map, submatrix_mulVec_equiv] at this
    exact e.surjective.injective_comp_right this

theorem presents_min (h : S.Presents 𝔶 B B') : ∃ (m : ℕ) (C C' : Matrix (Fin m) (Fin m) Λ), (m = 1 ∨ m = 2) ∧
    S.Presents 𝔶 C C' ∧ (∀ i j, C i j ∈ 𝔶) ∧ Carry 𝔶 B (B + S.q • B') C (C + S.q • C') := by
  obtain ⟨m, C, C', hC, c⟩ : ∃ (m : ℕ) (C C' : Matrix (Fin m) (Fin m) Λ), S.Presents 𝔶 C C' ∧
      Carry 𝔶 B (B + S.q • B') C (C + S.q • C') :=
    ⟨_, _, _, presents_equiv h (Fintype.equivFin n).symm, carry_equiv _ _ _⟩
  induction m with
  | zero =>
    obtain ⟨s, hs, s', -, e⟩ := hC.det₂
    rw [det_fin_zero, mul_one] at e
    exact (hs (e ▸ 𝔶.mul_mem_left _ (J_le.1 h.le).2.1)).elim
  | succ m ih =>
    by_cases! mem : ∀ i j, C i j ∈ 𝔶
    · refine ⟨_, C, C', by_contra fun hm => ?_, hC, mem, c⟩
      refine hC.corank _ (fun k => ?_) ((Pi.basisFun _ _).linearIndependent.comp _ (Fin.castLE_injective (by omega)))
      rw [show C.map (Ideal.Quotient.mk 𝔶) = 0 from Matrix.ext fun i j => Ideal.Quotient.eq_zero_iff_mem.2 (mem i j), zero_mulVec]
    · obtain ⟨i, j, u⟩ := mem
      obtain ⟨A, A', hA, a⟩ := presents_step hC u
      exact ih A A' hA (c.trans a)

end ArtinAllFields.EisensteinContinuation₃.ConeAux
