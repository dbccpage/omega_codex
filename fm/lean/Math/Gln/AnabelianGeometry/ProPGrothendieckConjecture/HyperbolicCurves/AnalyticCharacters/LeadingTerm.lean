import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open scoped Matrix Classical
section
variable {p d : ℕ} [Fact p.Prime]
def hasLeadingTermModPow (k : ℕ) (A : Matrix (Fin d) (Fin d) ℤ_[p]) (m : Matrix (Fin d) (Fin d) (ZMod p)) : Prop :=
  ∃ M : Matrix (Fin d) (Fin d) ℤ_[p], A = 1 + (p : ℤ_[p]) ^ (k + 2) • M ∧ PadicInt.toZMod.mapMatrix M = m
variable {k : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ_[p]} {m m' : Matrix (Fin d) (Fin d) (ZMod p)}
theorem toZMod_mapMatrix_pow_succ_smul (n : ℕ) (M : Matrix (Fin d) (Fin d) ℤ_[p]) : PadicInt.toZMod.mapMatrix ((p : ℤ_[p]) ^ (n + 1) • M) = 0 := by
  ext i j; simp
theorem exists_eq_smul_of_entries_mem_span (q : ℤ_[p]) (h : ∀ i j, A i j ∈ Ideal.span {q}) : ∃ M, A = q • M := by
  simp only [Ideal.mem_span_singleton] at h
  choose M hM using h
  exact ⟨.of M, Matrix.ext hM⟩
theorem hasLeadingTermModPow_mul (h : hasLeadingTermModPow k A m) (h' : hasLeadingTermModPow k B m') : hasLeadingTermModPow k (A * B) (m + m') := by
  obtain ⟨M, rfl, rfl⟩ := h
  obtain ⟨N, rfl, rfl⟩ := h'
  refine ⟨M + N + (p : ℤ_[p]) ^ (k + 2) • (M * N), ?_, by rw [map_add, map_add, toZMod_mapMatrix_pow_succ_smul, add_zero]⟩
  simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]; abel
theorem hasLeadingTermModPow_pow (h : hasLeadingTermModPow k A m) (n : ℕ) : hasLeadingTermModPow k (A ^ n) (n • m) := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih => rw [pow_succ, succ_nsmul]; exact hasLeadingTermModPow_mul ih h
theorem hasLeadingTermModPow_succ_of_zero (h : hasLeadingTermModPow k A 0) : ∃ m, hasLeadingTermModPow (k + 1) A m := by
  obtain ⟨M, rfl, e⟩ := h
  obtain ⟨N, rfl⟩ := exists_eq_smul_of_entries_mem_span (A := M) p fun i j => by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact congrFun (congrFun e i) j
  exact ⟨_, N, by rw [smul_smul, ← pow_succ], rfl⟩
theorem one_add_smul_pow_binomial (q : ℤ_[p]) (M : Matrix (Fin d) (Fin d) ℤ_[p]) (n : ℕ) : ∃ N, (1 + q • M) ^ n = 1 + ((n : ℤ_[p]) * q) • M + (q * q) • N := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨N, e⟩ := ih
    refine ⟨N + (n : ℤ_[p]) • (M * M) + q • (N * M), ?_⟩
    rw [pow_succ, e]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Nat.cast_succ]
    module
theorem hasLeadingTermModPow_succ_pow_prime (h : hasLeadingTermModPow k A m) : hasLeadingTermModPow (k + 1) (A ^ p) m := by
  obtain ⟨M, rfl, rfl⟩ := h
  obtain ⟨N, e⟩ := one_add_smul_pow_binomial ((p : ℤ_[p]) ^ (k + 2)) M p
  refine ⟨M + (p : ℤ_[p]) ^ (k + 1) • N, ?_, by rw [map_add, toZMod_mapMatrix_pow_succ_smul, add_zero]⟩
  rw [e]; module
theorem isClosed_exists_hasLeadingTermModPow (k : ℕ) : IsClosed {A : Matrix (Fin d) (Fin d) ℤ_[p] | ∃ m, hasLeadingTermModPow k A m} := by
  have : CompactSpace (Matrix (Fin d) (Fin d) ℤ_[p]) := inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  have h := (isCompact_range (f := fun M : Matrix (Fin d) (Fin d) ℤ_[p] => 1 + (p : ℤ_[p]) ^ (k + 2) • M) (by fun_prop)).isClosed
  convert h using 1
  ext A
  exact ⟨fun ⟨_, M, e, _⟩ => ⟨M, e.symm⟩, fun ⟨M, e⟩ => ⟨_, M, e.symm, rfl⟩⟩
theorem hasLeadingTermModPow_of_succ (h : hasLeadingTermModPow (k + 1) A m) : ∃ m, hasLeadingTermModPow k A m := by
  obtain ⟨M, rfl, -⟩ := h
  exact ⟨_, (p : ℤ_[p]) • M, by rw [smul_smul, ← pow_succ], rfl⟩
theorem eq_one_of_forall_hasLeadingTermModPow (n : ℕ) (h : ∀ k, ∃ m, hasLeadingTermModPow (n + k) A m) : A = 1 := by
  ext i j : 1
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  obtain ⟨_, M, rfl, -⟩ := h k
  have : ((p : ZMod (p ^ k))) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (p ^ k)
  simp [pow_add, this]
theorem exists_pow_hasLeadingTermModPow {E : Type} [Group E] (ρ : E →* Matrix (Fin d) (Fin d) ℤ_[p]) (k : ℕ) (a : E) : ∃ n ≠ 0, ∃ m, hasLeadingTermModPow k (ρ (a ^ n)) m := by
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let f := (PadicInt.toZModPow (p := p) (k + 2)).mapMatrix (m := Fin d)
  let φ := (f.toMonoidHom.comp ρ).toHomUnits
  have e : f (ρ (a ^ orderOf (φ a))) = 1 := congrArg Units.val (show φ (a ^ orderOf (φ a)) = 1 by rw [map_pow, pow_orderOf_eq_one])
  have e2 : f (ρ (a ^ orderOf (φ a)) - 1) = 0 := by rw [map_sub, e, map_one, sub_self]
  obtain ⟨M, hM⟩ := exists_eq_smul_of_entries_mem_span (A := ρ (a ^ orderOf (φ a)) - 1) (p ^ (k + 2)) fun i j => by
    rw [← PadicInt.ker_toZModPow]; exact congrFun (congrFun e2 i) j
  exact ⟨_, (orderOf_pos (φ a)).ne', _, M, by rw [← hM, add_sub_cancel], rfl⟩
end
theorem compactMatrixGroupHoms_holds : CompactMatrixGroupHoms := by
  intro p d _ E _ _ _ _ ρ l _ hρ hl hi
  obtain ⟨b, hb, hs, li⟩ := exists_linearIndependent (ZMod p) {m | ∃ k a, hasLeadingTermModPow k (ρ a) m}
  choose k a hk using fun β : b => hb β.2
  have : Fintype b := Fintype.ofFinite _
  let F : (Fin (d ^ 2 + 1) → ℚ_[p]) →ₗ[ℚ_[p]] (b → ℚ_[p]) := (LinearMap.funLeft ℚ_[p] ℚ_[p] a).comp (Fintype.linearCombination ℚ_[p] l)
  obtain ⟨c, hc, c0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := F) (by
    have := li.fintype_card_le_finrank
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [sq]; exact Nat.lt_succ_of_le (by convert this)))
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ i, c i • l i := ⟨_, rfl⟩
  have La : ∀ β, L (a β) = 0 := fun β => by rw [hL]; exact congrFun (LinearMap.mem_ker.1 hc) β
  have Lc : Continuous L := by
    rw [hL, Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (hl i).1.const_smul _
  have Lm : ∀ x y, L (x * y) = L x + L y := fun x y => by
    simp only [hL, Finset.sum_apply, Pi.smul_apply, ((hl _).2 x y).1, smul_add, Finset.sum_add_distrib]
  have L0 : ∀ x, ρ x = 1 → L x = 0 := fun x h => by
    simp only [hL, Finset.sum_apply, Pi.smul_apply, ((hl _).2 x x).2 h, smul_zero, Finset.sum_const_zero]
  have Lp : ∀ x (n : ℕ), L (x ^ n) = n * L x := fun x n => by
    induction n with
    | zero => simp [L0 1 (map_one ρ)]
    | succ n ih => rw [pow_succ, Lm, ih]; push_cast; ring
  let V : ℕ → Submodule (ZMod p) (Matrix (Fin d) (Fin d) (ZMod p)) := fun n =>
    { carrier := {m | ∃ x, L x = 0 ∧ hasLeadingTermModPow n (ρ x) m}
      zero_mem' := ⟨1, L0 1 (map_one ρ), 0, by simp, by simp⟩
      add_mem' := fun ⟨x, h1, h2⟩ ⟨y, h3, h4⟩ => ⟨x * y, by rw [Lm, h1, h3, add_zero], by rw [map_mul]; exact hasLeadingTermModPow_mul h2 h4⟩
      smul_mem' := fun s m ⟨x, h1, h2⟩ => ⟨x ^ s.val, by rw [Lp, h1, mul_zero], by
        have := hasLeadingTermModPow_pow h2 s.val
        rwa [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, ← map_pow] at this⟩ }
  have mo : Monotone V := monotone_nat_of_le_succ fun n m ⟨x, h1, h2⟩ => ⟨x ^ p, by rw [Lp, h1, mul_zero], by rw [map_pow]; exact hasLeadingTermModPow_succ_pow_prime h2⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ β, k β ≤ N := ⟨Finset.univ.sup k, fun β => Finset.le_sup (Finset.mem_univ β)⟩
  have mv : ∀ n m, m ∈ V n ↔ ∃ x, L x = 0 ∧ hasLeadingTermModPow n (ρ x) m := fun _ _ => Iff.rfl
  clear_value V
  have st : ∀ n x m, hasLeadingTermModPow (N + n) (ρ x) m → ∃ y, L y = L x ∧ ∃ m, hasLeadingTermModPow (N + (n + 1)) (ρ y) m := fun n x m h => by
    have h1 : Submodule.span (ZMod p) b ≤ V (N + n) := Submodule.span_le.2 fun β hβ =>
      mo ((hN ⟨β, hβ⟩).trans (Nat.le_add_right _ _)) ((mv _ _).2 ⟨_, La ⟨β, hβ⟩, hk ⟨β, hβ⟩⟩)
    obtain ⟨y, h2, h3⟩ := (mv _ _).1 <| (V _).neg_mem (h1 (hs.ge (Submodule.subset_span ⟨_, _, h⟩)))
    have := hasLeadingTermModPow_mul h h3
    rw [add_neg_cancel, ← map_mul] at this
    exact ⟨x * y, by rw [Lm, h2, add_zero], hasLeadingTermModPow_succ_of_zero this⟩
  refine c0 (funext (Fintype.linearIndependent_iff.1 hi c (hL.symm.trans (funext fun x => ?_))))
  obtain ⟨n, n0, hn⟩ := exists_pow_hasLeadingTermModPow ρ N x
  have cl : ∀ j, IsClosed {y | L y = L (x ^ n) ∧ ∃ m, hasLeadingTermModPow (N + j) (ρ y) m} := fun j =>
    (isClosed_eq Lc continuous_const).inter ((isClosed_exists_hasLeadingTermModPow (N + j)).preimage hρ)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => {y | L y = L (x ^ n) ∧ ∃ m, hasLeadingTermModPow (N + j) (ρ y) m})
    (fun j y ⟨h1, m, h2⟩ => ⟨h1, hasLeadingTermModPow_of_succ h2⟩) (fun j => by
      induction j with
      | zero => exact ⟨_, rfl, hn⟩
      | succ j ih =>
        obtain ⟨y, h1, m, h2⟩ := ih
        obtain ⟨z, h3, h4⟩ := st j y m h2
        exact ⟨z, h3.trans h1, h4⟩) (cl 0).isCompact cl
  rw [Set.mem_iInter] at hy
  have := (hy 0).1
  rw [L0 y (eq_one_of_forall_hasLeadingTermModPow N fun j => (hy j).2), Lp] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast n0)
end ProPGrothendieck.HyperbolicCurves
