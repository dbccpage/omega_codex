import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RealTripod.Commutator
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
open Gal Function
open Form (tmul_assoc tmul_one one_tmul)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {κ B B' : Type} [Field κ] [CommRing B] [CommRing B'] [Algebra κ B] [Algebra κ B']
  {a b c : Fin 3} {i j k : Fin (2 * D.b + 1)}

theorem vx_val_cases (a) (i : Fin (2 * D.b + 1)) :
    a.1 = 0 ∧ (vx D a i).1 = i ∨ a.1 = 1 ∧ (vx D a i).1 = 2 * D.b + 1 + i ∨ a.1 = 2 ∧ (vx D a i).1 = 2 * (2 * D.b + 1) + i := by fin_cases a <;> simp
theorem vx_eq_vx_iff : vx D a i = vx D b k ↔ a = b ∧ i = k := by have := vx_val_cases a i; have := vx_val_cases b k; omega
theorem vx_lt_vx_iff : vx D b k < vx D a i ↔ b < a ∨ b = a ∧ k < i := by have := vx_val_cases a i; have := vx_val_cases b k; omega
def blockIndexEquiv : Fin 3 × Fin (2 * D.b + 1) ≃ Fin (n₃ D + 1) := .ofBijective (fun a => vx D a.1 a.2)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => Prod.ext_iff.2 (vx_eq_vx_iff.1 e), by simp [n₃]; omega⟩)
theorem exists_vx_eq (x) : ∃ a i, vx D a i = x := ⟨_, _, blockIndexEquiv.apply_symm_apply x⟩
@[simp] theorem blockIndexEquiv_symm_vx : blockIndexEquiv.symm (vx D a i) = (a, i) := blockIndexEquiv.symm_apply_apply (a, i)

def ba : Fin 3 → Fin 3 := ![1, 0, 2]
theorem ba_val_cases : ∀ a : Fin 3, a.1 = 0 ∧ (ba a).1 = 1 ∨ a.1 = 1 ∧ (ba a).1 = 0 ∨ a.1 = 2 ∧ (ba a).1 = 2 := by decide
theorem swapFirstTwoBlocks_vx (a i) : swapFirstTwoBlocks D (vx D a i) = vx D (ba a) i := Fin.ext <| by
  have := vx_val_cases a i; have := vx_val_cases (ba a) i; have := ba_val_cases a
  rw [swapFirstTwoBlocks_val]; split_ifs <;> omega

theorem ex_s : ex (d₃ D) (sIx D c) (vx D a i) (vx D b k) = if c = 0 ∧ b = 0 ∧ a ≠ 0 ∨ c ≠ 0 ∧ a = c ∧ b ≠ c then 1 else 0 := by
  have h (a) (i : Fin (2 * D.b + 1)) : ((vx D a i).1 ≤ 2 * D.b ↔ a = 0) ∧ ((vx D a i).1 ≤ 4 * D.b + 1 ↔ a ≠ 2) := by have := vx_val_cases a i; omega
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  all_goals simp only [ex, sIx, d₃, Matrix.cons_val, Sum.elim_inl, Sum.elim_inr, swapFirstTwoBlocks_vx, ← not_le, h]; revert a b; decide

theorem sIx_inj : Injective (sIx D) := fun a b e => by
  have (x y : Fin 3) := congrArg (ex (d₃ D) · (vx D x 0) (vx D y 0)) e
  simp only [ex_s] at this
  clear e; revert a b; decide

variable (u : Fin (n₃ D) ⊕ Fin 3 → κˣ) (e : Bool) (s : Fin 3 → B)

def par (q : Fin (n₃ D) ⊕ Fin 3) : B := algebraMap κ B (u q) * ∏ a, if q = sIx D a then s a else 1
def sc (x y : Fin (n₃ D + 1)) : κ := ∏ q, (u q).1 ^ ex (d₃ D) q x y
def mu : Mat (n₃ D) B → Mat (n₃ D) B → Mat (n₃ D) B := scaledMul (d₃ D) (par u s ∘ .inl) (par u s ∘ .inr)
def tr {α : Type} (y : Mat n α) : Mat n α := if e then y else yᵀ
def bl (i k : Fin (2 * D.b + 1)) : Mat (n₃ D) B →ₗ[B] Mat 2 B where
  toFun y := .of fun a b => sc u (vx D a i) (vx D b k) • tr e y (vx D a i) (vx D b k)
  map_add' _ _ := by ext; cases e <;> simp [tr]
  map_smul' r _ := by ext; cases e <;> exact smul_comm (α := B) _ r _
def tn (V : Mat (2 * D.b) κ) (M : Mat 2 B) : Mat (n₃ D) B :=
  tr e (.of fun x y => V (blockIndexEquiv.symm x).2 (blockIndexEquiv.symm y).2 • (sc u x y)⁻¹ • M (blockIndexEquiv.symm x).1 (blockIndexEquiv.symm y).1)
def oneTensorSwitch (M M' : Mat 2 B) : Mat (n₃ D) B := tn u e 1 (if e then M else M')

variable {u e s} {x y : Mat (n₃ D) B} {V W : Mat (2 * D.b) κ} {M M' N N' : Mat 2 B} (f : B →ₐ[κ] B')

@[simp] theorem tr_tr {α : Type} (y : Mat n α) : tr e (tr e y) = y := by cases e <;> rfl
theorem map_par (q) : f (par u s q) = par u (f ∘ s) q := by simp [par, apply_ite f]
theorem sc_ne (x y) : sc u x y ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (Units.ne_zero _)
theorem sc_self (x) : sc u x x = 1 := Finset.prod_eq_one fun q _ => by
  rw [show ex (d₃ D) q x x = 0 from q.rec (fun _ => if_neg (by omega)) (ok₃.self · x), pow_zero]
theorem sc_vx_eq_sc_vx_zero (l : i ≤ k) (a) : sc u (vx D a i) (vx D a k) = sc u (vx D 0 i) (vx D 0 k) := Finset.prod_congr rfl fun q _ => congrArg _ <| by
  obtain j | c := q
  · exact (if_neg (by simp only [vx_val]; omega)).trans (if_neg (by simp only [vx_val]; omega)).symm
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  · simp [ex, d₃, disc, vx_eq_vx_iff]
  · exact (ex_s (c := 1)).trans (.trans (by simp) (ex_s (c := 1)).symm)
  · simp [ex, d₃, swapFirstTwoBlocks_vx, Nat.dist_add_add_left]

theorem scaledBlock_apply : bl u e i k y a b = sc u (vx D a i) (vx D b k) • tr e y (vx D a i) (vx D b k) := rfl
theorem bl_eq_zero_iff_tr_eq_zero : bl u e i k y a b = 0 ↔ tr e y (vx D a i) (vx D b k) = 0 := by simp [scaledBlock_apply, sc_ne]
variable (u e) in
theorem scaledBlock_diag : bl u e i i y a a = y (vx D a i) (vx D a i) := by rw [scaledBlock_apply, sc_self, one_smul]; cases e <;> rfl
variable (u e) in
theorem eq_of_forall_bl_eq (h : ∀ i k, bl u e i k x = bl u e i k y) : x = y := by
  rw [← tr_tr (e := e) x, ← tr_tr (e := e) y]; congr 1
  ext v w; obtain ⟨a, i, rfl⟩ := exists_vx_eq v; obtain ⟨b, k, rfl⟩ := exists_vx_eq w
  exact smul_right_injective B (sc_ne (u := u) (vx D a i) (vx D b k)) (congrFun₂ (h i k) a b)
@[simp] theorem bl_tn_eq_smul : bl u e i k (tn u e V M) = V i k • M := by
  ext; rw [scaledBlock_apply, tn, tr_tr, Matrix.of_apply, smul_comm]; simp [sc_ne]
theorem map_tensorMatrix : (tn u e V M).map f = tn u e V (M.map f) := by ext; cases e <;> simp [tn, tr]
theorem map_oneTensorSwitch : (oneTensorSwitch u e M M').map f = oneTensorSwitch u e (M.map f) (M'.map f) := by cases e <;> exact map_tensorMatrix f
@[simp] theorem tensorMatrix_zero_right : tn u e V (0 : Mat 2 B) = 0 := eq_of_forall_bl_eq u e (by simp)
@[simp] theorem tensorMatrix_zero_left : tn u e 0 M = 0 := eq_of_forall_bl_eq u e (by simp)
theorem tensorMatrix_one₄ : tn u e 1 (1 : Mat 2 B) = 1 := eq_of_forall_bl_eq u e fun i k => by
  ext a b
  rw [bl_tn_eq_smul, scaledBlock_apply, show tr e (1 : Mat (n₃ D) B) = 1 by simp [tr]]
  by_cases h : i = k <;> by_cases h' : a = b <;> simp [Matrix.one_apply, vx_eq_vx_iff, h, h', sc_self]
variable (u e) in
theorem oneTensorSwitch_one : oneTensorSwitch u e 1 (1 : Mat 2 B) = 1 := by rw [oneTensorSwitch, ite_self, tensorMatrix_one₄]
theorem smul_one_add_smul_sw (r t : B) : r • 1 + t • oneTensorSwitch u e N (-N) = oneTensorSwitch u e (r • 1 + t • N) (r • 1 - t • N) := eq_of_forall_bl_eq u e fun i k => by
  rw [← oneTensorSwitch_one u e]; cases e <;> simp [oneTensorSwitch, smul_comm r ((1 : Mat _ κ) i k), smul_comm t ((1 : Mat _ κ) i k), sub_eq_add_neg]
theorem smul_one_sub_smul_sw (r t : B) : r • 1 - t • oneTensorSwitch u e N (-N) = oneTensorSwitch u e (r • 1 - t • N) (r • 1 + t • N) := by
  simpa [sub_eq_add_neg] using smul_one_add_smul_sw (u := u) (e := e) (N := N) r (-t)

theorem sc_scaledStructureConst (x y z) : sc u x z • scaledStructureConst (d₃ D) (par u s ∘ .inl) (par u s ∘ .inr) x y z =
    (sc u x y * sc u y z) • ∏ c, s c ^ (ex (d₃ D) (sIx D c) x y + ex (d₃ D) (sIx D c) y z - ex (d₃ D) (sIx D c) x z) := by
  rw [scaledStructureConst_eq, Sum.elim_comp_inl_inr]
  simp only [par, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  rw [← Algebra.smul_def, smul_smul]
  congr 1
  · simp only [sc, ← Finset.prod_mul_distrib, ← pow_add]
    refine Finset.prod_congr rfl fun q _ => congrArg _ (Nat.add_sub_cancel' ?_)
    obtain j | c := q
    exacts [by simp only [ex, Sum.elim_inl]; split_ifs <;> omega, ok₃.tri c x y z]
  · simp only [← Finset.prod_pow, ite_pow, one_pow]; rw [Finset.prod_comm]; simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]

theorem bl_mu : bl u e i k (mu u s x y) = ∑ j, if e then tmul s (bl u e i j x) (bl u e j k y) else tmul s (bl u e i j y) (bl u e j k x) := by
  suffices ∀ x y, bl u true i k (mu u s x y) = ∑ j, tmul s (bl u true i j x) (bl u true j k y) by
    cases e
    exacts [(congrArg (bl u true i k) ok₃.transpose).trans (this yᵀ xᵀ), this x y]
  intro x y; ext a b
  simp only [scaledBlock_apply, tr, if_true, Matrix.sum_apply, tmul, Matrix.of_apply, mu, dmul_apply_eq_sum, Finset.smul_sum]
  rw [← blockIndexEquiv.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  rw [show blockIndexEquiv (c, j) = vx D c j from rfl, ← smul_mul_assoc, ← smul_mul_assoc, sc_scaledStructureConst, mul_comm (sc u _ _)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ex_s]
  congr 3
  clear * -; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Fin.prod_univ_three] <;> exact mul_comm _ _

theorem mu_tn_tn : mu u s (tn u e V M) (tn u e W N) = if e then tn u e (V * W) (tmul s M N) else tn u e (W * V) (tmul s N M) := eq_of_forall_bl_eq u e fun i k => by
  cases e <;> simp [bl_mu, tmul_smul, smul_tmul, smul_smul, Matrix.mul_apply, Finset.sum_smul, mul_comm]
theorem mu_sw_sw : mu u s (oneTensorSwitch u e M M') (oneTensorSwitch u e N N') = oneTensorSwitch u e (tmul s M N) (tmul s N' M') := by cases e <;> simp [oneTensorSwitch, mu_tn_tn]
theorem bl_mu_sw_left : bl u e i k (mu u s (oneTensorSwitch u e M M') y) = if e then tmul s M (bl u e i k y) else tmul s (bl u e i k y) M' := by
  simp only [bl_mu, oneTensorSwitch, bl_tn_eq_smul, tmul_smul, smul_tmul]; cases e <;> simp [Matrix.one_apply]
theorem bl_mu_sw_right : bl u e i k (mu u s y (oneTensorSwitch u e M M')) = if e then tmul s (bl u e i k y) M else tmul s M' (bl u e i k y) := by
  simp only [bl_mu, oneTensorSwitch, bl_tn_eq_smul, tmul_smul, smul_tmul]; cases e <;> simp [Matrix.one_apply]
theorem bl_sw_conj : bl u e i k (mu u s (oneTensorSwitch u e M M') (mu u s y (oneTensorSwitch u e M' M))) = tmul s M (tmul s (bl u e i k y) M') := by
  cases e <;> simp [bl_mu_sw_left, bl_mu_sw_right, tmul_assoc]
theorem bl_sw_commutator : bl u e i k (mu u s (oneTensorSwitch u e N (-N)) y - mu u s y (oneTensorSwitch u e N (-N))) = tmul s N (bl u e i k y) - tmul s (bl u e i k y) N := by
  cases e <;> simp [bl_mu_sw_left, bl_mu_sw_right, tmul_neg, neg_tmul, neg_add_eq_sub]

variable (u) in
theorem tri_iff {π : Fin (n₃ D + 1) → _} {σ : Fin 3 → Fin 3} (h : ∀ a i, π (vx D a i) = vx D (σ a) i) :
    y.submatrix π π ∈ tri _ B e ↔ ∀ i k a b, b < a ∨ b = a ∧ k < i → bl u e i k y (σ a) (σ b) = 0 := by
  refine Iff.trans (b := ∀ v w, w < v → tr e y (π v) (π w) = 0) (by cases e; exacts [forall_comm, .rfl]) ?_
  simp only [bl_eq_zero_iff_tr_eq_zero, ← h, ← vx_lt_vx_iff]
  refine ⟨fun h _ _ _ _ => h _ _, fun h v w => ?_⟩
  obtain ⟨a, i, rfl⟩ := exists_vx_eq v; obtain ⟨b, k, rfl⟩ := exists_vx_eq w; apply h

theorem of_upper (h : ∀ i k, Upper (bl u e i k y)) (v w) (o : Out e v w ∨ v = w) : y v w = 0 := by
  obtain o | rfl := o
  · exact (tri_iff u (y := y) (π := id) (σ := id) fun _ _ => rfl).2 (fun i k a b l => h i k a b (by omega)) v w o
  · obtain ⟨a, i, rfl⟩ := exists_vx_eq v; exact (scaledBlock_diag u e).symm.trans (h i i a a le_rfl)

theorem swap_tri {r : B} (h : ∀ N : Mat 2 B, N 1 0 = 0 → N 2 0 = 0 → N 2 1 = 0 → ∀ a b, b ≤ a → tmul s M (tmul s N M') (ba a) (ba b) = r * N a b)
    (m : y ∈ tri _ B e) : letI y' := (mu u s (oneTensorSwitch u e M M') (mu u s y (oneTensorSwitch u e M' M))).submatrix (swapFirstTwoBlocks D) (swapFirstTwoBlocks D); y' ∈ tri _ B e ∧ ∀ v, y' v v = r * y v v := by
  have z := (tri_iff u (y := y) (π := id) (σ := id) fun _ _ => rfl).1 m
  have h (i k) := h (bl u e i k y) (z i k 1 0 (.inl (by decide))) (z i k 2 0 (.inl (by decide))) (z i k 2 1 (.inl (by decide)))
  refine ⟨(tri_iff u swapFirstTwoBlocks_vx).2 fun i k a b l => ?_, fun v => ?_⟩
  · rw [bl_sw_conj, h i k a b (by omega)]; exact mul_eq_zero_of_right _ (z i k a b l)
  · obtain ⟨a, i, rfl⟩ := exists_vx_eq v
    rw [Matrix.submatrix_apply, swapFirstTwoBlocks_vx]
    exact (scaledBlock_diag u e).symm.trans (by rw [bl_sw_conj, h i i a a le_rfl, scaledBlock_diag])

end ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
