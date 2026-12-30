import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Matrix Module
open scoped Kronecker
section
variable {R S : Type} [CommRing R] [CommRing S] {r : ℕ}
def beA (a : Matrix (Fin r) (Fin r) R) : Matrix (Fin r × Fin r) (Fin r × Fin r) R := a ⊗ₖ a.adjugateᵀ
variable (R r) in
def bracketKroneckerMap : Matrix (Fin r) (Fin r) R →ₗ[R] Matrix (Fin r × Fin r) (Fin r × Fin r) R where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by ext; simp; ring
  map_smul' a b := by ext; simp; ring
theorem bracketKroneckerMap_apply (a : Matrix (Fin r) (Fin r) R) : bracketKroneckerMap R r a = a ⊗ₖ 1 - 1 ⊗ₖ aᵀ := rfl
theorem kroneckerAdjugate_mul (a b : Matrix (Fin r) (Fin r) R) : beA (a * b) = beA a * beA b := by
  rw [beA, adjugate_mul_distrib, transpose_mul, mul_kronecker_mul]; rfl
theorem kroneckerAdjugate_one : beA (1 : Matrix (Fin r) (Fin r) R) = 1 := by simp [beA]
theorem kroneckerAdjugate_smul (c : R) (a : Matrix (Fin r) (Fin r) R) : beA (c • a) = (c * c ^ (r - 1)) • beA a := by
  simp [beA, adjugate_smul, smul_kronecker, kronecker_smul, smul_smul, mul_comm]
theorem kroneckerAdjugate_map (f : R →+* S) (a : Matrix (Fin r) (Fin r) R) : (beA a).map f = beA (a.map f) := by
  have := f.map_adjugate a
  simp only [RingHom.mapMatrix_apply] at this
  ext; simp [beA, ← this]
theorem bracketKroneckerMap_map (f : R →+* S) (a : Matrix (Fin r) (Fin r) R) : (bracketKroneckerMap R r a).map f = bracketKroneckerMap S r (a.map f) := by
  ext; simp [bracketKroneckerMap_apply, one_apply, apply_ite f]
theorem bracketKroneckerMap_commutator (a b : Matrix (Fin r) (Fin r) R) : bracketKroneckerMap R r (a * b - b * a) = bracketKroneckerMap R r a * bracketKroneckerMap R r b - bracketKroneckerMap R r b * bracketKroneckerMap R r a := by
  simp only [map_sub, bracketKroneckerMap_apply, mul_sub, sub_mul, ← mul_kronecker_mul, mul_one, one_mul, transpose_mul]
  abel
theorem bracketKroneckerMap_conj {g g' : Matrix (Fin r) (Fin r) R} (h : g * g' = 1) (a) : bracketKroneckerMap R r (g * a * g') = beA g * bracketKroneckerMap R r a * beA g' := by
  have e : ∀ {g g' : Matrix (Fin r) (Fin r) R}, g * g' = 1 → g.adjugate = g.det • g' := fun h => by rw [← mul_one (adjugate _), ← h, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
  have d : g.det * g'.det = 1 := by rw [← det_mul, h, det_one]
  simp only [bracketKroneckerMap_apply, beA, mul_sub, sub_mul, ← mul_kronecker_mul, mul_one, ← transpose_mul, e h, e (mul_eq_one_comm.1 h), smul_mul_assoc, mul_smul_comm, smul_smul, h, d, one_smul, transpose_one, mul_assoc]
def beR (v u : Matrix (Fin r) (Fin r) R) : Matrix (Fin r × Fin r) (Fin r × Fin r) R := .of fun s t => v s.1 s.2 * u t.2 t.1
theorem bracketKroneckerMap_mul_beR (a v u : Matrix (Fin r) (Fin r) R) : bracketKroneckerMap R r a * beR v u = beR (a * v - v * a) u := by
  ext ⟨i, j⟩ t
  simp [bracketKroneckerMap_apply, beR, mul_apply, Fintype.sum_prod_type, one_apply, mul_sub, Finset.mul_sum, mul_comm, mul_left_comm]
theorem beR_mul_bracketKroneckerMap (a v u : Matrix (Fin r) (Fin r) R) : beR v u * bracketKroneckerMap R r a = beR v (u * a - a * u) := by
  ext s ⟨i, j⟩
  simp [bracketKroneckerMap_apply, beR, mul_apply, Fintype.sum_prod_type, one_apply, mul_sub, Finset.mul_sum, mul_comm, mul_left_comm]
end
variable {K : Type} [Field K] {r : ℕ}
theorem single_sub_mem_of_bracket_closed [CharZero K] (I : Submodule K (Matrix (Fin r) (Fin r) K)) (h : ∀ a, ∀ v ∈ I, a * v - v * a ∈ I) {i j : Fin r} (n : i ≠ j) (m : single i j 1 ∈ I) (k l : Fin r) :
    single k l 1 - (if k = l then single i i 1 else 0) ∈ I := by
  have m' : single j i (1 : K) ∈ I := by
    have := h (single j i 1) _ (h (single j i 1) _ m)
    refine (I.smul_mem_iff (show (-2 : K) ≠ 0 by norm_num)).1 ?_
    convert this using 1
    simp [mul_add, add_mul, n, two_smul, sub_eq_add_neg]
  have e : single k l (1 : K) - (if k = l then single i i 1 else 0) = single k i 1 * single i l 1 - single i l 1 * single k i 1 := by
    split_ifs with c
    · simp [c]
    · simp [single_mul_single_of_ne, Ne.symm c]
  rw [e]
  by_cases c : l = i
  · by_cases d : k = i
    · simp [c, d]
    · rw [← neg_mem_iff, neg_sub]
      refine h _ _ ?_
      simpa [single_mul_single_of_ne, Ne.symm d] using h (single k j 1) _ m'
  · refine h _ _ ?_
    simpa [single_mul_single_of_ne, c] using h (single j l 1) _ m
theorem le_finrank_of_bracketKroneckerMap_mem [CharZero K] (r2 : 2 ≤ r) (A : Submodule K (Matrix (Fin r × Fin r) (Fin r × Fin r) K)) (o : 1 ∈ A) (m : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (d : ∀ a, bracketKroneckerMap K r a ∈ A) :
    (r ^ 2 - 1) ^ 2 + 1 ≤ finrank K A := by
  have := Fin.nontrivial_iff_two_le.2 r2
  obtain ⟨i, j, n⟩ := exists_pair_ne (Fin r)
  let t : Fin r → Fin r → Matrix (Fin r) (Fin r) K := fun k l => single k l 1 - if k = l then single i i 1 else 0
  let Rl : Matrix (Fin r) (Fin r) K →ₗ[K] Matrix (Fin r) (Fin r) K →ₗ[K] _ := .mk₂ K beR (fun _ _ _ => by ext; simp [beR, add_mul]) (fun _ _ _ => by ext; simp [beR, mul_assoc])
    (fun _ _ _ => by ext; simp [beR, mul_add]) (fun _ _ _ => by ext; simp [beR, mul_left_comm])
  have h0 : beR (single i j 1) (single i j 1) ∈ A := by
    refine (A.smul_mem_iff (show (-2 : K) ≠ 0 by norm_num)).1 ?_
    convert m _ (d (single i j 1)) _ (d (single i j 1)) using 1
    rw [show beR (single i j (1 : K)) (single i j 1) = single i j 1 ⊗ₖ (single i j 1)ᵀ by
      ext; simp only [beR, single_apply, of_apply, kroneckerMap_apply, transpose_apply, ite_and]; split_ifs <;> simp]
    simp [bracketKroneckerMap_apply, mul_add, add_mul, ← mul_kronecker_mul, n, n.symm, two_smul, sub_eq_add_neg]
  have h1 : ∀ k l k' l', beR (t k l) (t k' l') ∈ A := fun k l k' l' => single_sub_mem_of_bracket_closed (A.comap (Rl (t k l))) (fun a v b => by
      rw [← neg_mem_iff, neg_sub]
      exact show beR _ _ ∈ A from beR_mul_bracketKroneckerMap a _ v ▸ m _ b _ (d a)) n
    (single_sub_mem_of_bracket_closed (A.comap (Rl.flip (single i j 1))) (fun a v b => show beR _ _ ∈ A from bracketKroneckerMap_mul_beR a v _ ▸ m _ (d a) _ b) n h0 k l) k' l'
  let I := {q : Fin r × Fin r // q ≠ (i, i)}
  let f : Matrix (Fin r × Fin r) (Fin r × Fin r) K →ₗ[K] Matrix I I K × K :=
    { toFun := fun M => (M.submatrix (↑) (↑), ∑ k, M (i, i) (k, k))
      map_add' := fun _ _ => by ext <;> simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext <;> simp [Finset.mul_sum] }
  have tp : A.map f = ⊤ := eq_top_iff.2 fun ⟨N, c⟩ _ => by
    have : ∀ N, (N, 0) ∈ A.map f := fun N => N.induction_on' (zero_mem _) (fun a b u v => by simpa using add_mem u v) fun q q' x => by
      refine ⟨_, A.smul_mem x (h1 q.1.1 q.1.2 q'.1.2 q'.1.1), Prod.ext (Matrix.ext fun s s' => ?_) ?_⟩
      · have e : ∀ q s : I, t q.1.1 q.1.2 s.1.1 s.1.2 = (if q = s then 1 else 0) ∧ t q.1.2 q.1.1 s.1.2 s.1.1 = if q = s then 1 else 0 := fun q s => by
          have : ¬ (i = s.1.1 ∧ i = s.1.2) := fun c => s.2 (Prod.ext c.1.symm c.2.symm)
          by_cases c : q.1.1 = q.1.2 <;> simp [t, c, eq_comm (a := q.1.2) (b := q.1.1), single_apply, this, show q = s ↔ _ from Subtype.ext_iff.trans Prod.ext_iff, and_comm]
        show x * (_ * _) = single q q' x s s'
        rw [(e _ _).1, (e _ _).2, single_apply, ite_and]
        split_ifs <;> simp
      · have : ∑ k, t q'.1.2 q'.1.1 k k = 0 := by
          show trace _ = 0
          by_cases c : q'.1.2 = q'.1.1 <;> simp [t, c]
        simp [f, beR, ← Finset.mul_sum, this]
    have e : f 1 = (1, 1) := Prod.ext (submatrix_one _ Subtype.val_injective) (by simp [f, one_apply])
    simpa using add_mem ((A.map f).smul_mem c ⟨1, o, e⟩) (this (N - c • 1))
  have := A.finrank_map_le f
  rw [tp, finrank_top, finrank_prod, finrank_matrix, finrank_self] at this
  simpa [I, sq] using this
end ProPGrothendieck.HyperbolicCurves
