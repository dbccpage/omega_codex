import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.NilpotentBlocks
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.ModuloSmallSubspace

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Cu
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {τ ι κ B : Type} [Fintype ι] [Fintype κ] [Fintype B]
def pw (B : Type) (U : Submodule K (ι → K)) : Submodule K (ι × B → K) where
  carrier := {x | ∀ c, (fun a => x (a, c)) ∈ U}
  add_mem' a b c := U.add_mem (a c) (b c)
  zero_mem' _ := U.zero_mem
  smul_mem' r _ a c := U.smul_mem r (a c)
theorem finrank_powerSubmodule (U : Submodule K (ι → K)) : Module.finrank K (pw B U) = card B * Module.finrank K U := by
  let e : pw B U ≃ₗ[K] (B → U) :=
    { toFun := fun x c => ⟨_, x.2 c⟩, invFun := fun y => ⟨fun a => (y a.2).1 a.1, fun c => (y c).2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]; simp
theorem rank_le (M : Matrix κ ι K) (S : Submodule K (ι → K)) (S' : Submodule K (κ → K)) (h : ∀ x ∈ S, M *ᵥ x ∈ S') :
    M.rank + Module.finrank K S ≤ card ι + Module.finrank K S' := by
  obtain ⟨Q, q⟩ := S.exists_isCompl
  have a := Submodule.finrank_add_eq_of_isCompl q
  have b : LinearMap.range M.mulVecLin ≤ S' ⊔ Q.map M.mulVecLin := by
    rw [LinearMap.range_eq_map, ← q.sup_eq_top, Submodule.map_sup]
    exact sup_le_sup_right (Submodule.map_le_iff_le_comap.2 h) _
  have c := (Submodule.finrank_mono b).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have d := Q.finrank_map_le M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at a
  unfold Matrix.rank; omega

variable [Fintype τ] [DecidableEq τ] {ν i : ℕ}
abbrev ExponentBox₆ (τ : Type) (ν : ℕ) := τ → Fin (ν + 1)
def BoxExtendedMatrix [DecidableEq κ] (ν : ℕ) (v : τ) (A : Matrix κ κ K) : Matrix (κ × ExponentBox₆ τ ν) (κ × ExponentBox₆ τ ν) K := fun x y =>
  (if ∀ u ≠ v, x.2 u = y.2 u then ∑ m : Fin (ν + 1), NilpotentBlockAux K ν m (y.2 v) • (((x.2 v : ℕ) : Matrix κ κ K) + A) ^ (m : ℕ) else 0) x.1 y.1
def sp (κ : Type) (ν : ℕ) (v : τ) : κ × ExponentBox₆ τ ν ≃ Fin (ν + 1) × (κ × ({u // u ≠ v} → Fin (ν + 1))) :=
  ((Equiv.refl κ).prodCongr (Equiv.funSplitAt v _)).trans ⟨fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.1, x.2.2), fun _ => rfl, fun _ => rfl⟩
theorem Ev_eq [DecidableEq κ] (v : τ) (A : Matrix κ κ K) : BoxExtendedMatrix ν v A = (lam ν (blockDiagonal fun _ => A)).submatrix (sp κ ν v) (sp κ ν v) := by
  ext x y
  have e : ∀ k m : ℕ, ((k : Matrix _ _ K) + blockDiagonal fun _ : {u // u ≠ v} → Fin (ν + 1) => A) ^ m = blockDiagonal fun _ => ((k : Matrix κ κ K) + A) ^ m :=
    fun k m => ((map_pow (blockDiagonalRingHom κ _ K) (k + fun _ => A) m).trans (by rw [map_add, map_natCast]; rfl)).symm
  have f : (∀ u ≠ v, x.2 u = y.2 u) ↔ (sp κ ν v x).2.2 = (sp κ ν v y).2.2 := ⟨fun h => funext fun u => h u.1 u.2, fun h u n => congrFun h ⟨u, n⟩⟩
  simp only [BoxExtendedMatrix, lam, submatrix_apply, e, Matrix.sum_apply, Matrix.smul_apply, blockDiagonal_apply, f]
  split_ifs
  · simp only [Matrix.sum_apply, Matrix.smul_apply]; rfl
  · simp
def zs (z : (τ → ℤ) → W.M.F) (w : κ → τ → ℤ) (s : Finset τ) (x : κ × ExponentBox₆ τ ν) : W.M.F := z fun u => (if u ∈ s then w x.1 u else 0) + (x.2 u : ℕ)
theorem step (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0) (T : OneLevelFiltrationLaws W) {z : (τ → ℤ) → W.M.F} {ε : ℝ}
    (per : ∀ s s' : τ → ℤ, (∀ v, (s v : K) = s' v) → z s = z s') (L : ∀ s v, LineIntervalCondition (fun x => z (Function.update s v x)) ν i ε)
    (m : PointNilpotentModule K τ i) {s : Finset τ} {v : τ} (n : v ∉ s) :
    Bij (BoxExtendedMatrix ν v (m.φ (.X v))) ∧ DD (BoxExtendedMatrix ν v (m.φ (.X v))) (zs z m.w s) (zs z m.w (insert v s)) ≤ ε := by
  rw [Ev_eq]
  refine ⟨bij_sub (lam_bij hK _) _ _, ?_⟩
  have := familyDist_nilpotentBlock_le_of_line hK T (A := blockDiagonal fun _ : {u // u ≠ v} → Fin (ν + 1) => m.φ (.X v)) (g := fun x => (fun u => (m.w x.1 u : K), x.2))
    (s := fun x => m.w x.1 v) (z := fun x a => z (Function.update (fun u => (if u ∈ s then m.w x.1 u else 0) +
      if h : u = v then 0 else (x.2 ⟨u, h⟩ : ℕ)) v a)) (fun x y k => by
      rw [blockDiagonal_apply] at k
      exact Prod.ext (funext (m.blk v _ _ fun e => k (by simp [e]))) (by_contra fun e => k (if_neg e))) (fun x y k => by
      obtain ⟨k, k'⟩ := Prod.ext_iff.1 k
      refine ⟨congrFun k v, fun a a' e => per _ _ fun u => ?_⟩
      by_cases h : u = v
      · simp [h, e]
      · have : x.2 = y.2 := k'
        simp [h, apply_ite (Int.cast : ℤ → K), show (m.w x.1 u : K) = _ from congrFun k u, this]) (by
      rw [← blockDiagonal_diagonal (fun _ x => (m.w x v : K)), ← blockDiagonal_sub, ← blockDiagonal_pow, ← blockDiagonal_zero]
      exact congrArg _ (funext fun _ => m.nil v)) fun _ => L _ _
  refine le_of_eq_of_le ?_ ((matrixDistance_submatrix T (lam_bij hK _) (sp _ ν v) (sp _ ν v) _ _).trans_le this)
  congr 1 <;> refine funext fun x => congrArg z (funext fun u => ?_) <;> by_cases h : u = v <;> simp [h, n, sp]

variable (m m' : PointNilpotentModule K τ i)
def Sp (d : τ → ℕ) : Submodule K (Matrix m.κ m.κ K × Matrix m'.κ m'.κ K) := .span K (m.φ.prod m'.φ '' {P | ∀ v, P.degreeOf v ≤ d v})
omit [Fintype τ] [DecidableEq τ] in
theorem degreeSpan_mul_mem {d d' d'' : τ → ℕ} (h : d + d' ≤ d'') {a b} (ha : a ∈ Sp m m' d) (hb : b ∈ Sp m m' d') : a * b ∈ Sp m m' d'' := by
  have := Submodule.mul_mem_mul ha hb
  rw [Sp, Sp, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨P, p, rfl⟩, _, ⟨Q, q, rfl⟩, rfl⟩
  exact ⟨P * Q, fun v => (MvPolynomial.degreeOf_mul_le _ _ _).trans ((add_le_add (p v) (q v)).trans (h v)), map_mul _ _ _⟩
def bk (E : Matrix (m.κ × B) (m.κ × B) K) (E' : Matrix (m'.κ × B) (m'.κ × B) K) (c c' : B) : Matrix m.κ m.κ K × Matrix m'.κ m'.κ K :=
  (.of fun x y => E (x, c) (y, c'), .of fun x y => E' (x, c) (y, c'))
theorem Ev_mem (v : τ) (c c') : bk m m' (BoxExtendedMatrix ν v (m.φ (.X v))) (BoxExtendedMatrix ν v (m'.φ (.X v))) c c' ∈ Sp m m' (Pi.single v ν) := by
  unfold bk BoxExtendedMatrix
  by_cases h : ∀ u ≠ v, c u = c' u
  · simp only [if_pos h]
    have : ∑ k : Fin (ν + 1), NilpotentBlockAux K ν k (c' v) • m.φ.prod m'.φ (((c v : ℕ) + .X v) ^ (k : ℕ)) ∈ Sp m m' (Pi.single v ν) :=
      sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun u => (MvPolynomial.degreeOf_pow_le _ _ _).trans (by
        have := MvPolynomial.degreeOf_add_le u (MvPolynomial.C ((c v : ℕ) : ℤ)) (.X v)
        rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X, map_natCast] at this
        refine (Nat.mul_le_mul (Nat.le_of_lt_succ k.2) this).trans ?_
        by_cases e : u = v <;> simp [e]), rfl⟩)
    convert this using 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  · simp only [if_neg h]; exact zero_mem _
end Cu
open Cu
theorem res2 {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (T : OneLevelFiltrationLaws W) {τ : Type} [Fintype τ] [DecidableEq τ] {z : (τ → ℤ) → W.M.F} {ν i : ℕ} {ε ε' : ℝ} {R : ℝ≥0}
    (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0) (per : ∀ s s' : τ → ℤ, (∀ v, (s v : K) = s' v) → z s = z s')
    (L : ∀ s v, LineIntervalCondition (fun x => z (Function.update s v x)) ν i ε) (cl : ∀ s, dist (z s) ((z s).clip R) ≤ ε') (m m' : PointNilpotentModule K τ i)
    (θ : Matrix m'.κ m.κ K) (η : ℝ) (h : Bij θ) (tw : Tw2 m m' θ ν η) :
    ∃ c : τ → ℤ, DD θ (fun x => z (m.w x + c)) (fun x => z (m'.w x + c)) ≤ 2 * card τ * ε + 2 * ε' + 4 * R * √η := by
  have key : ∀ s : Finset τ, ∃ E E', (Bij E ∧ DD E (zs (ν := ν) z m.w ∅) (zs z m.w s) ≤ s.card * ε) ∧
      (Bij E' ∧ DD E' (zs z m'.w ∅) (zs z m'.w s) ≤ s.card * ε) ∧ ∀ c c', bk m m' E E' c c' ∈ Sp m m' fun v => if v ∈ s then ν else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, 1, ⟨bij_unit isUnit_one, by simp [T.op_one]⟩, ⟨bij_unit isUnit_one, by simp [T.op_one]⟩, fun c c' => ?_⟩
      by_cases e : c = c'
      · exact Submodule.subset_span ⟨1, by simp, by ext <;> simp [bk, e, one_apply]⟩
      · convert zero_mem (Sp m m' _); ext <;> simp [bk, e, one_apply]
    | insert v s n ih =>
      obtain ⟨E, E', a, a', k⟩ := ih
      have b := step hK T per L m n
      have b' := step hK T per L m' n
      rw [Finset.card_insert_of_notMem n, Nat.cast_add_one, add_one_mul]
      refine ⟨_, _, ⟨bij_mul b.1 a.1, (matrixDistance_mul_le T a.1 b.1 _ _ _).trans (add_le_add a.2 b.2)⟩,
        ⟨bij_mul b'.1 a'.1, (matrixDistance_mul_le T a'.1 b'.1 _ _ _).trans (add_le_add a'.2 b'.2)⟩, fun c c' => ?_⟩
      convert sum_mem (t := Finset.univ) fun x _ => degreeSpan_mul_mem m m' (d'' := fun u => if u ∈ insert v s then ν else 0)
        (fun u => by by_cases e : u = v <;> simp [e, n]) (Ev_mem m m' v c x) (k x c') using 1
      ext <;> simp [bk, Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type_right]
  obtain ⟨E, E', a, a', k⟩ := key Finset.univ
  obtain ⟨U, U', u, tw⟩ := tw
  obtain ⟨b, e⟩ := T.pi_op (fun _ : ExponentBox₆ τ ν => θ) (fun c => ds fun x => zs z m.w .univ (x, c)) fun _ => h
  rw [T.pi_directSum] at e
  generalize hΘ : (blockDiagonal fun _ : ExponentBox₆ τ ν => θ) = Θ at b e
  have r := rank_le (Θ * E - E' * Θ) (pw _ U) (pw _ U') fun x hx c => by
    have : ∀ p ∈ Sp m m' fun v => if v ∈ Finset.univ then ν else 0, ∀ y ∈ U, θ *ᵥ p.1 *ᵥ y - p.2 *ᵥ θ *ᵥ y ∈ U' := fun p hp y hy => by
      induction hp using Submodule.span_induction with
      | mem _ q => obtain ⟨P, q, rfl⟩ := q; exact tw P (by simpa using q) y hy
      | zero => simp
      | add p q _ _ a b => convert add_mem a b using 1; simp only [Prod.fst_add, Prod.snd_add, add_mulVec, mulVec_add]; abel
      | smul r p _ a => convert U'.smul_mem r a using 1; simp only [Prod.smul_fst, Prod.smul_snd, smul_mulVec, mulVec_smul, smul_sub]
    convert sum_mem (t := Finset.univ) fun c' _ => this _ (k c c') _ (hx c') using 1
    ext y
    simp only [mulVec_mulVec, ← sub_mulVec, Finset.sum_apply]
    simp [← hΘ, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type_right, blockDiagonal_apply, bk]
  have n := T.nr _ _ _ R η (bij_mul b a.1) (bij_mul a'.1 b) ((ds (zs z m.w ∅)).within_clip_self R) (by
    rw [finrank_powerSubmodule, finrank_powerSubmodule, card_prod] at r
    have r' : ((Θ * E - E' * Θ).rank : ℝ) + card (ExponentBox₆ τ ν) * Module.finrank K U ≤ card m.κ * card (ExponentBox₆ τ ν) + card (ExponentBox₆ τ ν) * Module.finrank K U' := by
      exact_mod_cast r
    rw [card_prod, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left u (card (ExponentBox₆ τ ν)).cast_nonneg])
  have c₀ : dist (ds (zs (ν := ν) z m.w ∅)) ((ds (zs z m.w ∅)).clip R) ≤ ε' := by rw [← T.directSum_clip]; exact T.ds_le _ _ _ fun _ => cl _
  have c₁ := ((T.op_iso _ (bij_mul b a.1)).1.dist_eq _ _).trans_le c₀
  have c₂ := ((T.op_iso _ (bij_mul a'.1 b)).1.dist_eq _ _).trans_le c₀
  have c₃ := ((T.op_iso _ b).1.dist_eq _ _).trans_le a.2
  have c₄ := a'.2
  rw [← T.op_mul _ _ b a.1, dist_comm] at c₃
  rw [DD, ← T.operator_directSum Θ (zs z m.w ∅) _ b fun x y k => by
    have : x.2 = y.2 := by_contra fun e => k (by rw [← hΘ, blockDiagonal_apply, if_neg e])
    simp [zs, this], ← T.op_mul _ _ a'.1 b] at c₄
  rw [dist_comm] at c₂
  have f := (dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add c₃ c₁) n))
    ((dist_triangle _ _ _).trans (add_le_add c₂ c₄)))
  rw [e, ← T.pi_directSum] at f
  obtain ⟨c, -, hc⟩ := Finset.exists_min_image Finset.univ
    (fun c : ExponentBox₆ τ ν => DD θ (fun x => zs z m.w .univ (x, c)) fun x => zs z m'.w .univ (x, c)) Finset.univ_nonempty
  refine ⟨fun u => (c u : ℕ), le_trans (le_of_eq_of_le (b := DD θ (fun x => zs z m.w .univ (x, c)) fun x => zs z m'.w .univ (x, c))
    (by simp only [zs, Finset.mem_univ, if_true]; rfl) (abs_le_of_sq_le_sq' ?_ dist_nonneg).2) (f.trans_eq (by rw [Finset.card_univ]; ring))⟩
  rw [T.pi_dist, le_div_iff₀ (Nat.cast_pos.2 card_pos), mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun x hx => pow_le_pow_left₀ dist_nonneg (hc x hx) 2
theorem jetLines_restriction (T : BasicLawsStatement) : ResStmt := fun K _ W _ _ _ _ _ _ _ _ _ a b c d m m' θ η h tw => res2 (T K W) a b c d m m' θ η h tw.two

end JetModuleSystems.U
