import Mathlib

noncomputable section
open Matrix
namespace PadicSections.G.TraceIdentity
variable {k : Type} [Field k] {d e : ℕ}

theorem ginv (M : Matrix (Fin d) (Fin d) k) : ∃ G : Matrix (Fin d) (Fin d) k, M * G * M = M := by
  obtain ⟨h, hh⟩ := (Matrix.toLin' M).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨g, hg⟩ := h.exists_extend
  refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun v => ?_
  have h1 := LinearMap.congr_fun hg ⟨Matrix.toLin' M v, v, rfl⟩
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hh ⟨Matrix.toLin' M v, v, rfl⟩)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 ⊢
  rw [h1]; exact h2

theorem cancel {m : ℕ} {b : Matrix (Fin d) (Fin e) k} (hb : Function.Injective b.mulVec)
    {X Y : Matrix (Fin e) (Fin m) k} (h : b * X = b * Y) : X = Y := by
  refine Matrix.ext_iff_mulVec.2 fun v => hb ?_
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

theorem half (M G F : Matrix (Fin d) (Fin d) k) (hG : M * G * M = M) (b : Matrix (Fin d) (Fin e) k)
    (A : Matrix (Fin e) (Fin e) k) (hb : Function.Injective b.mulVec)
    (hr : ∀ v, v ∈ Set.range b.mulVec ↔ M.mulVec v = 0) (hA : F * b = b * A) :
    F.trace - (F * (G * M)).trace = A.trace := by
  have h1 : ∀ j, ∃ c, b.mulVec c = (1 - G * M).mulVec (Pi.single j 1) := fun j => (hr _).2 (by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hG, Matrix.mul_one, sub_self, Matrix.zero_mulVec])
  choose c hc using h1
  have h2 : b * (Matrix.of c).transpose = 1 - G * M := by
    ext i j
    have := congrFun (hc j) i
    rw [Matrix.mulVec_single_one] at this
    exact this
  have h3 : M * b = 0 := Matrix.ext_iff_mulVec.2 fun v => by
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]; exact (hr _).1 ⟨v, rfl⟩
  have h4 : (Matrix.of c).transpose * b = 1 := cancel hb (by
    rw [← Matrix.mul_assoc, h2, Matrix.sub_mul, Matrix.mul_assoc, h3]; simp)
  calc F.trace - (F * (G * M)).trace = (F * (1 - G * M)).trace := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    _ = A.trace := by
        rw [← h2, ← Matrix.mul_assoc, hA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h4, Matrix.one_mul]

theorem ker_iff (T E : Matrix (Fin d) (Fin d) k) (hE : E * E = E) (hT : T * E = E * T) (v : Fin d → k) :
    (E.mulVec v = v ∧ T.mulVec v = v) ↔ (1 - T * E).mulVec v = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← Matrix.mulVec_mulVec, h1, h2]
  · intro h
    have h1 : E.mulVec v = v := by
      rw [h, Matrix.mulVec_mulVec, hT, ← Matrix.mul_assoc, hE]
    refine ⟨h1, ?_⟩
    rw [← Matrix.mulVec_mulVec, h1] at h; exact h.symm

theorem main {e' : ℕ} (T F E : Matrix (Fin d) (Fin d) k) (Q : ℕ) (hE : E * E = E) (hT : T * E = E * T)
    (hF : F * E = E * F) (hQ : F * T * E = T ^ Q * F * E)
    (b : Matrix (Fin d) (Fin e) k) (A : Matrix (Fin e) (Fin e) k) (hb : Function.Injective b.mulVec)
    (hr : ∀ v, v ∈ Set.range b.mulVec ↔ E.mulVec v = v ∧ T.mulVec v = v) (hA : F * b = b * A)
    (b' : Matrix (Fin d) (Fin e') k) (A' : Matrix (Fin e') (Fin e') k) (hb' : Function.Injective b'.mulVec)
    (hr' : ∀ v, v ∈ Set.range b'.mulVec ↔ Eᵀ.mulVec v = v ∧ Tᵀ.mulVec v = v) (hA' : Fᵀ * b' = b' * A') :
    (F * E).trace - ∑ i ∈ Finset.range Q, (T ^ i * F * E).trace = A'.trace - Q * A.trace := by
  obtain ⟨G, hG⟩ := ginv (1 - T * E)
  set S := ∑ i ∈ Finset.range Q, T ^ i with hS
  have hEb : E * b = b := Matrix.ext_iff_mulVec.2 fun v => by
    rw [← Matrix.mulVec_mulVec]; exact ((hr _).1 ⟨v, rfl⟩).1
  have hTb : T * b = b := Matrix.ext_iff_mulVec.2 fun v => by
    rw [← Matrix.mulVec_mulVec]; exact ((hr _).1 ⟨v, rfl⟩).2
  have hEb' : Eᵀ * b' = b' := Matrix.ext_iff_mulVec.2 fun v => by
    rw [← Matrix.mulVec_mulVec]; exact ((hr' _).1 ⟨v, rfl⟩).1
  have hTi : ∀ i, T ^ i * b = b := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, hTb, ih]
  have hSb : S * b = (Q : k) • b := by
    rw [hS, Matrix.sum_mul, Finset.sum_congr rfl fun i _ => hTi i]; simp [Nat.cast_smul_eq_nsmul]
  have h1 := half (1 - T * E) G (S * F * E) hG b ((Q : k) • A) hb
    (fun v => (hr v).trans (ker_iff T E hE hT v)) (by
      rw [Matrix.mul_assoc, hEb, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hSb]; simp)
  have h2 := half (1 - T * E)ᵀ Gᵀ (F * E)ᵀ (by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc, hG]) b' A' hb'
    (fun v => (hr' v).trans ((ker_iff Tᵀ Eᵀ (by rw [← Matrix.transpose_mul, hE])
      (by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hT]) v).trans (by
        rw [Matrix.transpose_sub, Matrix.transpose_one, hT, Matrix.transpose_mul]))) (by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, hA', ← Matrix.mul_assoc, hEb'])
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_transpose] at h2
  have hES : E * S = S * E := (Commute.sum_right _ _ _ fun i _ => (Commute.pow_right hT.symm i)).eq
  have hg : (1 - T) * S = 1 - T ^ Q := mul_neg_geom_sum T Q
  have h3 : F * E * (1 - T * E) = (1 - T * E) * (S * F * E) := by
    have a1 : F * E * (T * E) = F * T * E := by
      rw [hT, mul_assoc F, ← mul_assoc E, hE, ← hT, mul_assoc]
    have a2 : T * E * (S * F * E) = T * (S * F * E) := by
      rw [mul_assoc T, ← mul_assoc E, ← mul_assoc E, hES, mul_assoc S E, ← hF, mul_assoc S, mul_assoc F, hE,
        mul_assoc S]
    rw [mul_sub, a1, hQ, sub_mul, a2, ← sub_mul, ← mul_assoc, ← mul_assoc, hg]
    noncomm_ring
  have h4 : ((1 - T * E) * G * (F * E)).trace = (S * F * E * (G * (1 - T * E))).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, h3, mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  have h5 : ∑ i ∈ Finset.range Q, (T ^ i * F * E).trace = (S * F * E).trace := by
    rw [hS, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  rw [Matrix.trace_smul, smul_eq_mul] at h1
  rw [h5, ← h1, ← h2, h4]; ring

end PadicSections.G.TraceIdentity
