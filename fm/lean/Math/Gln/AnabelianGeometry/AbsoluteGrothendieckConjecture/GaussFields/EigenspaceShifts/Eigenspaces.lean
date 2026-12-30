import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.EigenspaceShifts.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.R1

open Matrix

section Y

variable {CC N : Type*} [Field CC] [AddCommGroup N] [Module CC N] {d0 : ℕ}
  (na : N →ₗ[CC] N) (ev : N →ₗ[CC] (Fin d0 → CC))

theorem mem_ker_sub_smul_id_iff {v : N} {lam : CC} :
    v ∈ LinearMap.ker (na - lam • LinearMap.id) ↔ na v = lam • v := by
  simp [sub_eq_zero]

def shiftsEvalEigenspaces (B : Matrix (Fin d0) (Fin d0) CC) (δ : CC) : Prop :=
  ∀ (lam : CC) (y : Fin d0 → CC), y ∈ evalEigenspace na ev lam → B *ᵥ y ∈ evalEigenspace na ev (lam - δ)

theorem shiftsEvalEigenspaces_of (A : N →ₗ[CC] N) (B : Matrix (Fin d0) (Fin d0) CC) (δ : CC)
    (hA : ∀ v, na (A v) = A (na v - δ • v)) (hB : ∀ v, ev (A v) = B *ᵥ ev v) :
    shiftsEvalEigenspaces na ev B δ := by
  intro lam y hy
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨A v, ?_, hB v⟩
  rw [SetLike.mem_coe, mem_ker_sub_smul_id_iff] at hv ⊢
  rw [hA, hv, ← sub_smul, map_smul]

theorem shiftsEvalEigenspaces_one : shiftsEvalEigenspaces na ev 1 0 := by
  intro lam y hy
  rw [Matrix.one_mulVec, sub_zero]
  exact hy

theorem shiftsEvalEigenspaces_mul {B B' : Matrix (Fin d0) (Fin d0) CC} {δ δ' : CC}
    (h : shiftsEvalEigenspaces na ev B δ) (h' : shiftsEvalEigenspaces na ev B' δ') : shiftsEvalEigenspaces na ev (B * B') (δ + δ') := by
  intro lam y hy
  rw [← Matrix.mulVec_mulVec]
  have := h _ _ (h' lam y hy)
  rwa [sub_sub, add_comm δ' δ] at this

theorem shiftsEvalEigenspaces_pow {B : Matrix (Fin d0) (Fin d0) CC} {δ : CC} (h : shiftsEvalEigenspaces na ev B δ) :
    ∀ n : ℕ, shiftsEvalEigenspaces na ev (B ^ n) (n • δ) := by
  intro n
  induction n with
  | zero => simpa using shiftsEvalEigenspaces_one na ev
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact shiftsEvalEigenspaces_mul na ev ih h

theorem shiftsEvalEigenspaces_prod : ∀ (n : ℕ) (f : Fin n → Matrix (Fin d0) (Fin d0) CC) (δ : Fin n → CC),
    (∀ i, shiftsEvalEigenspaces na ev (f i) (δ i)) → shiftsEvalEigenspaces na ev (List.ofFn f).prod (∑ i, δ i) := by
  intro n
  induction n with
  | zero => intro f δ _; simpa using shiftsEvalEigenspaces_one na ev
  | succ n ih =>
    intro f δ hf
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact shiftsEvalEigenspaces_mul na ev (hf 0) (ih _ _ fun i => hf i.succ)

theorem evalEigenspace_le_U (A : N →ₗ[CC] N) (δ : CC)
    (hA : ∀ v, na (A v) = A (na v + δ • v)) (hB : ∀ v, ev (A v) = ev v) (lam : CC) :
    evalEigenspace na ev lam ≤ evalEigenspace na ev (lam + δ) := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨A v, ?_, hB v⟩
  rw [SetLike.mem_coe, mem_ker_sub_smul_id_iff] at hv ⊢
  rw [hA, hv, ← add_smul, map_smul, add_comm]

theorem evalEigenspace_act (s : CC →+* CC) (A : N →+ N) (hs : ∀ (c : CC) v, A (c • v) = s c • A v)
    (hna : ∀ v, A (na v) = na (A v)) (hev : ∀ v j, ev (A v) j = s (ev v j)) (lam : CC)
    {y : Fin d0 → CC} (hy : y ∈ evalEigenspace na ev lam) :
    (fun j => s (y j)) ∈ evalEigenspace na ev (s lam) := by
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨A v, ?_, funext fun j => hev v j⟩
  rw [SetLike.mem_coe, mem_ker_sub_smul_id_iff] at hv ⊢
  rw [← hna, hv, hs]

end Y

end AbsoluteGrothendieck.GaussFields.R1

end
