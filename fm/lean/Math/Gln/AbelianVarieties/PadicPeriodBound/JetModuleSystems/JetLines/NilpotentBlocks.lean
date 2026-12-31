import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LevelStatements

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open Polynomial
namespace Cu
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι κ ι' κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
theorem bij_unit [DecidableEq ι] {θ : Matrix ι ι K} (h : IsUnit θ) : Bij θ :=
  ⟨mulVec_injective_iff_isUnit.2 h, mulVec_surjective_iff_isUnit.2 h⟩
omit [Fintype μ] in
theorem bij_mul {θ' : Matrix μ κ K} {θ : Matrix κ ι K} (h' : Bij θ') (h : Bij θ) : Bij (θ' * θ) := by
  have : (θ' * θ).mulVec = θ'.mulVec ∘ θ.mulVec := funext fun x => (mulVec_mulVec x θ' θ).symm
  unfold Bij; rw [this]; exact h'.comp h
omit [Fintype κ] [Fintype κ'] in
theorem bij_sub {θ : Matrix κ ι K} (h : Bij θ) (e' : κ' ≃ κ) (e : ι' ≃ ι) : Bij (θ.submatrix e' e) := by
  have : (θ.submatrix e' e).mulVec = (e'.symm.arrowCongr (.refl K)) ∘ θ.mulVec ∘ (e.arrowCongr (.refl K)) :=
    funext fun x => submatrix_mulVec_equiv θ x e' e
  unfold Bij; rw [this]; exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))
variable [Nonempty ι] [Nonempty κ] [Nonempty ι'] [Nonempty κ'] [Nonempty μ]
abbrev DD (θ : Matrix κ ι K) (z : ι → W.M.F) (z' : κ → W.M.F) : ℝ := dist (op θ (ds z)) (ds z')
variable (T : OneLevelFiltrationLaws W) {θ : Matrix κ ι K} (h : Bij θ)
include T h
theorem matrixDistance_submatrix (e' : κ' ≃ κ) (e : ι' ≃ ι) (z : ι → W.M.F) (z') : DD (θ.submatrix e' e) (fun a => z (e a)) (fun a => z' (e' a)) = DD θ z z' := by
  have b := bij_sub (bij_unit (isUnit_one (M := Matrix ι ι K))) (.refl _) e
  have b' := bij_sub (bij_unit (isUnit_one (M := Matrix κ κ K))) (.refl _) e'
  have k : (1 : Matrix κ κ K).submatrix (Equiv.refl _) e' * θ.submatrix e' e = θ * (1 : Matrix ι ι K).submatrix (Equiv.refl _) e := by
    rw [submatrix_mul_equiv]; ext a c; simp [mul_apply, one_apply]
  rw [DD, ← (T.op_iso _ b').1.dist_eq, ← T.op_mul _ _ b' (bij_sub h _ _), k, T.op_mul _ _ h b,
    T.operator_directSum _ _ z b fun a' a n => congrArg z (by_contra fun x => n (one_apply_ne x)),
    T.operator_directSum _ _ z' b' fun a' a n => congrArg z' (by_contra fun x => n (one_apply_ne x))]
theorem matrixDistance_mul_le {θ' : Matrix μ κ K} (h' : Bij θ') (z : ι → W.M.F) (z' z'') : DD (θ' * θ) z z'' ≤ DD θ z z' + DD θ' z' z'' := by
  rw [DD, T.op_mul _ _ h' h, DD, ← (T.op_iso _ h').1.dist_eq (op θ _)]; exact dist_triangle _ _ _
theorem matrixDistance_const (y : W.M.F) : DD θ (fun _ => y) (fun _ => y) = 0 := by rw [DD, T.operator_directSum θ _ _ h fun _ _ _ => rfl, dist_self]
theorem familyDist_renaming_smul (g : Ren) (z : ι → W.M.F) (z') : DD θ (fun a => g • z a) (fun a => g • z' a) = DD θ z z' := by
  rw [DD, T.directSum_rename, T.directSum_rename, T.op_rn _ h, (T.rn_iso g).1.dist_eq]
theorem familyDist_boxAdd_le (z y : ι → W.M.F) (z' y') : DD θ (fun a => z a ⊞₂ y a) (fun a => z' a ⊞₂ y' a) ≤ DD θ z z' + DD θ y y' := by
  rw [DD, T.ds_box, T.ds_box, (T.op_iso _ h).2.2]; exact dist_box _ _ _ _
theorem familyDist_finsetBoxSum_le {σ : Type} (s : Finset σ) (z : ι → σ → W.M.F) (z' : κ → σ → W.M.F) {ε : ℝ} (H : ∀ r ∈ s, DD θ (z · r) (z' · r) ≤ ε) :
    DD θ (fun a => finsetBoxSum s (z a)) (fun a => finsetBoxSum s (z' a)) ≤ s.card * ε := by
  rw [← Finset.length_toList]
  simp only [← Finset.mem_toList] at H
  unfold finsetBoxSum
  generalize s.toList = l at *
  induction l with
  | nil => simpa using (matrixDistance_const T h 0).le
  | cons r l ih =>
    refine (familyDist_boxAdd_le T h _ _ _ _).trans ?_
    have := add_le_add (H r (by simp)) (ih fun r k => H r (by simp [k]))
    simp only [List.length_cons]; push_cast; linarith
theorem familyDist_le_add_two_mul {z y : ι → W.M.F} {z' y' : κ → W.M.F} {e : ℝ} (a : ∀ x, dist (y x) (z x) ≤ e) (a' : ∀ x, dist (z' x) (y' x) ≤ e) :
    DD θ y y' ≤ DD θ z z' + 2 * e := by
  have := T.ds_le _ _ _ a
  rw [← (T.op_iso _ h).1.dist_eq] at this
  linarith [T.ds_le _ _ _ a', dist_triangle4 (op θ (ds y)) (op θ (ds z)) (ds z') (ds y')]
theorem familyDist_mean_le (g : ℕ → Ren) (z : ι → W.M.F) (z') {N : ℕ} (hN : 0 < N) :
    DD θ (fun a => sN (fun i => g i • z a) N) (fun a => sN (fun i => g i • z' a) N) ≤ DD θ z z' := by
  have k : ∀ n : ℕ, DD θ (fun a => JetTheory.boxSum (fun i => g i • z a) n) (fun a => JetTheory.boxSum (fun i => g i • z' a) n) ≤ n * DD θ z z' := by
    intro n
    induction n with
    | zero => exact (matrixDistance_const T h 0).le.trans_eq (by simp)
    | succ n ih => refine (familyDist_boxAdd_le T h _ _ _ _).trans ?_; rw [familyDist_renaming_smul T h]; push_cast; linarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sN
  rw [DD, T.directSum_smul_comm, T.directSum_smul_comm, (T.op_iso _ h).2.1, HCone.dist_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ N0]
  exact k N
theorem familyDist_proj_le {Γ Δ : Type} {Z : NameSampleSpace → Γ} {Y : NameSampleSpace → Δ} {I J : Finset Name} (d : Disjoint I J) (hZ : DependsOn Z (I : Set Name))
    (hY : DependsOn Y (J : Set Name)) {z : ι → W.M.F} {z' : κ → W.M.F} {B : ℝ} (f : ∀ a, Fix (pair Z Y) (z a) ∧ nrm (z a) ^ 2 ≤ B)
    (f' : ∀ a, Fix (pair Z Y) (z' a) ∧ nrm (z' a) ^ 2 ≤ B) : DD θ (fun a => prZ Z (z a)) (fun a => prZ Z (z' a)) ≤ DD θ z z' := by
  obtain ⟨g, L, c, -⟩ := exists_copies d ∅
  refine le_of_forall_pos_le_add fun e e0 => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (B / (e / 2) ^ 2))
  have N0 : (0 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have k : ∀ u : W.M.F, Fix (pair Z Y) u ∧ nrm u ^ 2 ≤ B → dist (sN (fun i => g i • u) N) (prZ Z u) ≤ e / 2 := fun u a => by
    have := mean_blk c (a.1.livesOn (I := I ∪ J) fun x y k => Prod.ext (hZ fun i m => k i (by simp [Finset.mem_coe.1 m]))
      (hY fun i m => k i (by simp [Finset.mem_coe.1 m]))) (Nat.cast_pos.1 N0)
    rw [projLivesOn_eq_proj d hZ hY a.1] at this
    refine (abs_le_of_sq_le_sq' (this.trans ?_) (by positivity)).2
    have := (div_lt_iff₀ (by positivity)).1 ((le_max_right _ _).trans_lt hN)
    rw [div_le_iff₀ N0]; linarith [a.2]
  linarith [familyDist_le_add_two_mul T h (fun a => (dist_comm _ _).trans_le (k _ (f a))) (fun a => k _ (f' a)), familyDist_mean_le T h g z z' (Nat.cast_pos.1 N0)]
end Cu

namespace Cu
variable {K : Type} [Field K] {B B' : Type} [Fintype B] [DecidableEq B] {ν : ℕ}
theorem blk_pow {A : Matrix B B K} {g : B → B'} (h : ∀ x y, A x y ≠ 0 → g x = g y) (n : ℕ) : ∀ x y, (A ^ n) x y ≠ 0 → g x = g y := by
  induction n with
  | zero => exact fun x y k => congrArg g (by_contra fun n => k (by rw [pow_zero, one_apply_ne n]))
  | succ n ih =>
    intro x y k
    rw [pow_succ, mul_apply] at k
    obtain ⟨u, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
    exact (ih _ _ (left_ne_zero_of_mul k)).trans (h _ _ (right_ne_zero_of_mul k))
theorem blk_to {A : Matrix B B K} {g : B → B'} (h : ∀ x y, A x y ≠ 0 → g x = g y) (b : B') (n : ℕ) :
    (A.toBlock (g · = b) (g · = b)) ^ n = (A ^ n).toBlock (g · = b) (g · = b) := by
  induction n with
  | zero => simp [toBlock_one_self]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, toBlock_mul_eq_add _ (g · = b), show A.toBlock (fun x => ¬g x = b) (g · = b) = 0 from
      Matrix.ext fun x y => by_contra fun k => x.2 ((h _ _ k).trans y.2), Matrix.mul_zero, add_zero]
def Ψ (ν : ℕ) (N : Matrix B B K) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) K[X] →+* Matrix (Fin (ν + 1) × B) (Fin (ν + 1) × B) K :=
  (compRingEquiv _ _ _).toRingHom.comp (aeval N).toRingHom.mapMatrix
theorem Ψ_app (N : Matrix B B K) (A x y) : Ψ ν N A x y = aeval N (A x.1 y.1) x.2 y.2 := rfl
theorem evalNilpotent_eq_vandermonde (s : ℤ) (N : Matrix B B K) : evN ν s N = Ψ ν N (vandermonde fun c => C ((s + c : ℤ) : K) + X) := by
  ext x y; rw [Ψ_app, vandermonde_apply, map_pow, map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]; rfl
def NilpotentBlockAux (K : Type) [Field K] (ν : ℕ) := (vandermonde fun c : Fin (ν + 1) => ((c : ℕ) : K))⁻¹
def lam (ν : ℕ) (A : Matrix B B K) : Matrix (Fin (ν + 1) × B) (Fin (ν + 1) × B) K :=
  fun x y => (∑ m : Fin (ν + 1), NilpotentBlockAux K ν m y.1 • (((x.1 : ℕ) : Matrix B B K) + A) ^ (m : ℕ)) x.2 y.2
variable (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0)
include hK
omit [Fintype B] [DecidableEq B] in
theorem sub_ne {i j : Fin (ν + 1)} (l : i < j) : ((j : ℕ) : K) - (i : ℕ) ≠ 0 := by
  rw [← Nat.cast_sub l.le]; exact hK _ (Nat.sub_pos_of_lt l) (by omega)
theorem evN_unit (s : ℤ) (N : Matrix B B K) : IsUnit (evN ν s N) := by
  rw [evalNilpotent_eq_vandermonde]
  refine IsUnit.map _ ((isUnit_iff_isUnit_det _).2 ?_)
  rw [det_vandermonde]
  refine IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j l => ?_
  rw [add_sub_add_right_eq_sub, ← C_sub]
  exact isUnit_C.2 (Ne.isUnit (by simpa using sub_ne hK (Finset.mem_Ioi.1 l)))
theorem lam_eq (s : ℤ) (N : Matrix B B K) : evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹ = lam ν ((s : K) • 1 + N) := by
  have u : IsUnit (vandermonde fun c : Fin (ν + 1) => ((c : ℕ) : K)).det := by
    rw [det_vandermonde]
    exact IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j l => (sub_ne hK (Finset.mem_Ioi.1 l)).isUnit
  have e : evN ν 0 (0 : Matrix B B K) = (vandermonde fun c : Fin (ν + 1) => ((c : ℕ) : K)) ⊗ₖ 1 := by
    ext x y; simp [evN, _root_.smul_pow]
  rw [e, inv_eq_right_inv (B := NilpotentBlockAux K ν ⊗ₖ 1) (by rw [← mul_kronecker_mul, NilpotentBlockAux, mul_nonsing_inv _ u, mul_one, one_kronecker_one])]
  ext x y
  have : ((s + x.1 : ℤ) : K) • (1 : Matrix B B K) + N = (x.1 : ℕ) + ((s : K) • 1 + N) := by
    rw [Int.cast_add, add_smul, Int.cast_natCast, Nat.cast_smul_eq_nsmul, nsmul_one]; abel
  simp [mul_apply, Fintype.sum_prod_type, lam, evN, one_apply, Matrix.sum_apply, mul_comm, -Int.cast_add, this]
theorem th_bij (s : ℤ) (N : Matrix B B K) : Bij (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹) :=
  bij_unit ((evN_unit hK s N).mul (isUnit_nonsing_inv_iff.2 (evN_unit hK 0 0)))
theorem lam_bij (A : Matrix B B K) : Bij (lam ν A) := by simpa [lam_eq hK] using th_bij hK 0 A
theorem familyDist_nilpotentBlock_le_of_line [Nonempty B] {W : LeveledPartitionPartyModel K} (T : OneLevelFiltrationLaws W) {A : Matrix B B K} {g : B → B'} {s : B → ℤ} {z : B → ℤ → W.M.F} {i : ℕ} {ε : ℝ}
    (h : ∀ x y, A x y ≠ 0 → g x = g y) (hs : ∀ x y, g x = g y → (s x : K) = s y ∧ ∀ a a' : ℤ, (a : K) = a' → z x a = z y a')
    (nil : (A - diagonal fun x => (s x : K)) ^ i = 0) (L : ∀ x, LineIntervalCondition (z x) ν i ε) :
    DD (lam ν A) (fun x => z x.2 x.1) (fun x => z x.2 (s x.2 + x.1)) ≤ ε := by
  have h' : ∀ (d : B → K) x y, (diagonal d + A) x y ≠ 0 → g x = g y := fun d x y k => by_contra fun n =>
    k (by rw [Matrix.add_apply, diagonal_apply_ne _ fun e => n (congrArg g e), by_contra fun k => n (h x y k), add_zero])
  refine T.blocks _ (fun x => g x.2) (fun x => g x.2) _ _ _ (lam_bij hK A) (fun x y k => ?_) ?_
  · rw [lam, Matrix.sum_apply] at k
    obtain ⟨m, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
    exact blk_pow (h' _) _ _ _ (right_ne_zero_of_mul k)
  intro b ne _ bj
  obtain ⟨x₀, rfl⟩ : ∃ x, g x = b := ne.elim fun a => ⟨_, a.2⟩
  haveI : Nonempty {x // g x = g x₀} := ⟨⟨x₀, rfl⟩⟩
  let e : Fin (ν + 1) × {x // g x = g x₀} ≃ {a : Fin (ν + 1) × B // g a.2 = g x₀} :=
    ⟨fun x => ⟨(x.1, x.2), x.2.2⟩, fun x => (x.1.1, ⟨x.1.2, x.2⟩), fun _ => rfl, fun _ => rfl⟩
  have := L x₀ _ ((diagonal (fun x => -(s x : K)) + A).toBlock (g · = g x₀) (g · = g x₀)) (s x₀) (by
    rw [blk_to (h' _), ← diagonal_neg, neg_add_eq_sub, nil]; rfl)
  rw [lam_eq hK] at this
  refine (matrixDistance_submatrix T bj e e _ _).symm.trans_le (le_of_eq_of_le ?_ this)
  refine congrArg₂ dist (congrArg₂ op ?_ (congrArg ds (funext fun x => (hs _ _ x.2.2).2 _ _ rfl)))
    (congrArg ds (funext fun x => (hs _ _ x.2.2).2 _ _ (by simp [e, (hs _ _ x.2.2).1])))
  · · ext x y
      simp only [lam, submatrix_apply, toBlock_apply, Matrix.sum_apply, Matrix.smul_apply]
      refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
      refine (congrFun (congrFun (blk_to (h' fun _ => ((x.1 : ℕ) : K)) (g x₀) m) x.2) y.2).symm.trans ?_
      refine congrFun (congrFun (congrArg (· ^ (m : ℕ)) (Matrix.ext fun a c => ?_)) _) _
      by_cases k : a = c
      · subst k; simp [toBlock_apply, Matrix.natCast_apply, (hs _ _ a.2).1]
      · simp [toBlock_apply, Matrix.natCast_apply, k, Subtype.ext_iff.not.1 k]
end Cu

end JetModuleSystems.U
