import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.Capelli
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
section
open Matrix Equiv
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.CapelliMultilinearExpansion
open UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {n : ℕ} {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
def op {R : Type} [Ring R] {m : ℕ} (x : Fin m → R) : R := (List.ofFn x).prod
theorem op_succ {R : Type} [Ring R] {m : ℕ} (x : Fin (m + 1) → R) : op x = x 0 * op fun k => x k.succ := by
  simp [op, List.ofFn_succ]
theorem op_sum {κ : Type} [Fintype κ] (x : Fin n → κ → B) :
    op (fun k => ∑ a, x k a) = ∑ r : Fin n → κ, op fun k => x k (r k) :=
  (MultilinearMap.mkPiAlgebraFin ℂ n B).map_sum x
theorem op_smul (c : Fin n → ℂ) (x : Fin n → B) : op (fun k => c k • x k) = (∏ k, c k) • op x :=
  (MultilinearMap.mkPiAlgebraFin ℂ n B).map_smul_univ c x
theorem comm_op {y : B} {m : ℕ} (w : Fin m → B) (h : ∀ k, y * w k = w k * y) : y * op w = op w * y := by
  induction m with
  | zero => simp [op]
  | succ m ih =>
    rw [op_succ, ← mul_assoc, h, mul_assoc, ih _ (fun k => h _), mul_assoc]
theorem op_mul_phi (φ : A →+* B) {m : ℕ} (w : Fin m → B) (y : Fin m → A) (h : ∀ x k, φ x * w k = w k * φ x) :
    op (fun k => w k * φ (y k)) = op w * φ (op y) := by
  induction m with
  | zero => simp [op]
  | succ m ih =>
    rw [op_succ, op_succ w, op_succ y, ih _ _ (fun x k => h x _), map_mul]
    have := comm_op (y := φ (y 0)) (fun k => w k.succ) (fun k => h _ _)
    rw [mul_assoc, ← mul_assoc (φ (y 0)), this]; simp only [mul_assoc]
theorem aux_operator_identity {σ : Type} (w : σ → ℤ → B) {m : ℕ} (r : Fin m → σ) (p : ℤ) :
    pr w (List.ofFn r) p = op fun k => w (r k) (p + k.val) := by
  induction m generalizing p with
  | zero => simp [op, pr]
  | succ m ih =>
    rw [List.ofFn_succ, pr, ih, op_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, add_zero]
    congr 2; funext k; congr 1; push_cast; ring
section ext
variable {e : Fin n → B}
def lc (e : Fin n → B) : (Fin n → ℂ) →ₗ[ℂ] B := Fintype.linearCombination ℂ e
theorem lc_sq (he : ∀ i j, e i * e j = -(e j * e i)) (v : Fin n → ℂ) : lc e v * lc e v = 0 := by
  have a : lc e v * lc e v = ∑ i, ∑ j, (v i * v j) • (e i * e j) := by
    simp only [lc, Fintype.linearCombination_apply, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [a]; apply half (y := 0)
  nth_rewrite 1 [Finset.sum_comm]
  rw [add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [he j i, mul_comm (v j)]; simp
def anticommutingProductAlternatingMap (he : ∀ i j, e i * e j = -(e j * e i)) : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] B :=
  (ExteriorAlgebra.lift ℂ ⟨lc e, lc_sq he⟩).toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ n)
theorem anticommutingProductAlternatingMap_apply (he : ∀ i j, e i * e j = -(e j * e i)) (v : Fin n → Fin n → ℂ) :
    anticommutingProductAlternatingMap he v = op fun k => lc e (v k) := by
  simp [anticommutingProductAlternatingMap, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def, op]
theorem lc_single (a : Fin n) : lc e (Pi.single a 1) = e a := by
  simp [lc, Fintype.linearCombination_apply_single]
theorem op_perm (he : ∀ i j, e i * e j = -(e j * e i)) (τ : Perm (Fin n)) :
    op (fun k => e (τ k)) = (Perm.sign τ : ℤ) • op e := by
  have := (anticommutingProductAlternatingMap he).map_perm (fun a => (Pi.single a 1 : Fin n → ℂ)) τ
  simpa [anticommutingProductAlternatingMap_apply, lc_single, Units.smul_def, Function.comp_def] using this
theorem op_noninj (he : ∀ i j, e i * e j = -(e j * e i)) (r : Fin n → Fin n) (hr : ¬ Function.Injective r) :
    op (fun k => e (r k)) = 0 := by
  have := (anticommutingProductAlternatingMap he).map_eq_zero_of_not_injective (fun k => (Pi.single (r k) 1 : Fin n → ℂ)) (fun hi =>
    hr fun a b h => hi (by simp [h]))
  simpa [anticommutingProductAlternatingMap_apply, lc_single] using this
end ext
theorem sum_fun {M : Type} [AddCommMonoid M] (t : (Fin n → Fin n) → M) (h0 : ∀ r, ¬ Function.Injective r → t r = 0) :
    ∑ r, t r = ∑ τ : Perm (Fin n), t τ := by
  have := Finset.sum_map (Finset.univ : Finset (Perm (Fin n)))
    ⟨fun τ => (τ : Fin n → Fin n), DFunLike.coe_injective⟩ t
  simp only [Function.Embedding.coeFn_mk] at this
  rw [← this]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => h0 r fun hi => hr ?_
  exact Finset.mem_map.2 ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.1 hi), Finset.mem_univ _, rfl⟩
def OrderedColumnDet (G : Fin n → Fin n → A) : A := ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) • op fun k => G k (τ k)
theorem orderedProd_sum_eq_mul_orderedColumnDet {e : Fin n → B} (φ : A →+* B) (he : ∀ i j, e i * e j = -(e j * e i))
    (hc : ∀ x a, φ x * e a = e a * φ x) (G : Fin n → Fin n → A) :
    op (fun k => ∑ a, e a * φ (G k a)) = op e * φ (OrderedColumnDet G) := by
  have t := fun r : Fin n → Fin n => op_mul_phi φ (fun k => e (r k)) (fun k => G k (r k)) (fun x k => hc x _)
  rw [op_sum, sum_fun]
  · rw [OrderedColumnDet, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [t τ, op_perm he, map_zsmul, smul_mul_assoc, mul_smul_comm]
  · intro r hr
    rw [t r, op_noninj he r hr, zero_mul]
theorem op_det {e : Fin n → B} (he : ∀ i j, e i * e j = -(e j * e i)) (h : Matrix (Fin n) (Fin n) ℂ) :
    op (fun k => ∑ d, h k d • e d) = h.det • op e := by
  have a := orderedProd_sum_eq_mul_orderedColumnDet (A := ℂ) (algebraMap ℂ B) he (fun x a => Algebra.commutes x (e a)) h
  have b : OrderedColumnDet (A := ℂ) h = h.det := by
    rw [← det_transpose, det_apply']
    simp [OrderedColumnDet, op, List.prod_ofFn, transpose_apply]
  rw [b] at a
  have c : (fun k => ∑ d, h k d • e d) = fun k => ∑ a, e a * algebraMap ℂ B (h k a) := by
    funext k; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Algebra.smul_def, Algebra.commutes]
  rw [c, a, Algebra.smul_def, Algebra.commutes]
end RamanujanSelberg.CapelliMultilinearExpansion
end
end
section
open Matrix Equiv
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.CapelliMultilinearExpansion
open UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {n : ℕ} {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {φ : A →+* B} {e ι : Fin n → B}
theorem listProd_ofFn_id_eq_orderedProd (e : Fin n → B) : el e (List.ofFn (id : Fin n → Fin n)) = op e := by
  rw [el, aux_operator_identity]; rfl
theorem cancel (h : IsExteriorTensorAlgebra φ e ι) {x y : A} (hxy : op e * φ x = op e * φ y) : x = y :=
  h.eq (List.nodup_ofFn.2 Function.injective_id) (by rw [listProd_ofFn_id_eq_orderedProd]; exact hxy)
theorem Md_sum_smul_eq_det_smul_of_map_smul (h : IsExteriorTensorAlgebra φ e ι) (hφ : ∀ (c : ℂ) x, φ (c • x) = c • φ x) (P : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → Fin n → A) : OrderedColumnDet (fun k a => ∑ c, P c a • v k c) = P.det • OrderedColumnDet v := by
  let e' : Fin n → B := fun c => ∑ a, P c a • e a
  have he' : ∀ i j, e' i * e' j = -(e' j * e' i) := by
    intro i j
    simp only [e', Finset.sum_mul_sum, smul_mul_smul_comm, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h.ee, mul_comm (P i _), smul_neg]
  have hc' : ∀ x c, φ x * e' c = e' c * φ x := by
    intro x c
    simp only [e', Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h.ce]
  have a := orderedProd_sum_eq_mul_orderedColumnDet φ h.ee h.ce (fun k a => ∑ c, P c a • v k c)
  have b := orderedProd_sum_eq_mul_orderedColumnDet φ he' hc' v
  have c : (fun k => ∑ a, e a * φ (∑ c, P c a • v k c)) = fun k => ∑ c, e' c * φ (v k c) := by
    funext k
    simp only [e', map_sum, hφ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    exact Finset.sum_comm
  have d : op e' = P.det • op e := op_det h.ee P
  rw [c, b, d] at a
  refine cancel h ?_
  rw [← a, hφ, mul_smul_comm, smul_mul_assoc]
def ShiftedColumnEntry (E : Fin n → Fin n → A) (s0 : ℂ) (k a b : Fin n) : A :=
  E a b + if a = b then algebraMap ℂ A (s0 - k.val) else 0
theorem eq_neg_sum_shiftedColumnEntry (h : IsExteriorTensorAlgebra φ e ι) (E : Fin n → Fin n → A) (s0 : ℂ) (b k : Fin n) :
    ww φ e E (algebraMap ℂ A (-s0)) b (0 + (k.val : ℤ)) = -∑ a, e a * φ (ShiftedColumnEntry E s0 k a b) := by
  have hx : algebraMap ℂ A (-s0) + (((0 + (k.val : ℤ)) : ℤ) : A) = -algebraMap ℂ A (s0 - k.val) := by
    simp [map_sub, map_neg]; abel
  rw [ww, hx, eta]
  simp only [ShiftedColumnEntry, map_add, mul_add, Finset.sum_add_distrib, apply_ite φ, map_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_neg, mul_neg]
  abel
theorem Md_sum_smul_Fm_eq_det_neg_smul (h : IsExteriorTensorAlgebra φ e ι) (hφ : ∀ (c : ℂ) x, φ (c • x) = c • φ x) {E : Fin n → Fin n → A} (hE : SatisfiesGLCommutationRelations E)
    (s0 : ℂ) {C : A} (hC : IsCapelliElement φ e E (algebraMap ℂ A (-s0)) 0 C) (H : Matrix (Fin n) (Fin n) ℂ) :
    OrderedColumnDet (fun k a => ∑ d, H k d • ShiftedColumnEntry E s0 k a d) = (-H).det • C := by
  have hx : ∀ y, algebraMap ℂ A (-s0) * y = y * algebraMap ℂ A (-s0) := fun y => Algebra.commutes _ y
  have hr : ∀ r : Fin n → Fin n, op (fun k => ww φ e E (algebraMap ℂ A (-s0)) (r k) (0 + k.val)) =
      op (fun k => e (r k)) * φ C := by
    intro r
    by_cases hi : Function.Injective r
    · have := hC (List.ofFn r) (List.nodup_ofFn.2 hi) (by simp)
      rw [el, aux_operator_identity, aux_operator_identity] at this
      exact this
    · have nd : ¬ (List.ofFn r).Nodup := fun t => hi (List.nodup_ofFn.1 t)
      have := pr_eq_zero_of_not_nodup (h.alt_ww_of_glCommutationRelations hE hx) nd 0
      rw [aux_operator_identity] at this
      rw [this, op_noninj h.ee r hi, zero_mul]
  have a : (fun k => ∑ a, e a * φ (∑ d, H k d • ShiftedColumnEntry E s0 k a d)) =
      fun k => ∑ d, (-H) k d • ww φ e E (algebraMap ℂ A (-s0)) d (0 + k.val) := by
    funext k
    simp only [eq_neg_sum_shiftedColumnEntry h, Matrix.neg_apply, neg_smul, smul_neg, neg_neg, map_sum, hφ, Finset.mul_sum,
      mul_smul_comm, Finset.smul_sum, Finset.sum_neg_distrib]
    exact Finset.sum_comm
  have b : ∀ r : Fin n → Fin n, op (fun k => (-H) k (r k) • ww φ e E (algebraMap ℂ A (-s0)) (r k) (0 + k.val)) =
      (∏ k, (-H) k (r k)) • (op (fun k => e (r k)) * φ C) := fun r => by
    rw [op_smul (fun k => (-H) k (r k)) (fun k => ww φ e E (algebraMap ℂ A (-s0)) (r k) (0 + k.val)), hr]
  have c : ∑ r : Fin n → Fin n, (∏ k, (-H) k (r k)) • op (fun k => e (r k)) = (-H).det • op e := by
    rw [← op_det h.ee, op_sum]
    exact Finset.sum_congr rfl fun r _ => (op_smul _ _).symm
  refine cancel h ?_
  rw [← orderedProd_sum_eq_mul_orderedColumnDet φ h.ee h.ce, hφ, a, op_sum]
  simp only [b, ← smul_mul_assoc, ← Finset.sum_mul, c]
  rw [mul_smul_comm, smul_mul_assoc]
theorem scal_hom {S : Type} [Fintype S] [DecidableEq S] (c : ℂ) (x : A) :
    Matrix.scalar S (c • x) = c • Matrix.scalar S x := by
  ext i j; by_cases hij : i = j <;> simp [hij]
theorem Md_sum_smul_eq_det_smul (P : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → Fin n → A) :
    OrderedColumnDet (fun k a => ∑ c, P c a • v k c) = P.det • OrderedColumnDet v := by
  obtain ⟨e, ι, h0⟩ := exists_exterior_interior_matrices (σ := Fin n) (A := A)
  exact Md_sum_smul_eq_det_smul_of_map_smul h0 scal_hom P v
theorem Md_sum_smul_Fm_eq_det_smul {E : Fin n → Fin n → A} (hE : SatisfiesGLCommutationRelations E) (s0 : ℂ) (H : Matrix (Fin n) (Fin n) ℂ) :
    OrderedColumnDet (fun k a => ∑ d, H k d • ShiftedColumnEntry E s0 k a d) = H.det • OrderedColumnDet (fun k a => ShiftedColumnEntry E s0 k a k) := by
  obtain ⟨e, ι, h0⟩ := exists_exterior_interior_matrices (σ := Fin n) (A := A)
  obtain ⟨C, hC⟩ := h0.exC hE (x := algebraMap ℂ A (-s0)) (fun y => Algebra.commutes _ y) 0
  have a := Md_sum_smul_Fm_eq_det_neg_smul h0 scal_hom hE s0 hC H
  have b := Md_sum_smul_Fm_eq_det_neg_smul h0 scal_hom hE s0 hC 1
  have c : (fun k a => ∑ d, (1 : Matrix (Fin n) (Fin n) ℂ) k d • ShiftedColumnEntry E s0 k a d) = fun k a => ShiftedColumnEntry E s0 k a k := by
    funext k a; simp [Matrix.one_apply, ite_smul]
  have d : (-H) = (-1) * H := by simp
  rw [c] at b
  rw [a, b, d, det_mul, smul_smul, mul_comm]
end RamanujanSelberg.CapelliMultilinearExpansion
end
end
section
open Matrix Equiv
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open RamanujanSelberg.CapelliMultilinearExpansion in
theorem CapelliMultilinearExpansion.capelliColumnDet_eq_orderedColumnDet {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] (E : Fin n → Fin n → A) (u : ℂ) :
    capelliColumnDet E u = OrderedColumnDet (fun k a => ShiftedColumnEntry E (u + ((n : ℂ) - 1) / 2) k a k) := by
  simp only [capelliColumnDet, OrderedColumnDet, op, ShiftedColumnEntry, List.ofFn_eq_map]
open RamanujanSelberg.CapelliMultilinearExpansion in
theorem CapelliMultilinearExpansion.rdet_eq_sum_perm {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] (E : Fin n → Fin n → A) (u : ℂ) :
    capelliReversedDet E u = ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) •
      op (fun k => ShiftedColumnEntry E (u + ((n : ℂ) - 1) / 2) k (τ k.rev) k.rev) := by
  simp only [capelliReversedDet, op, ShiftedColumnEntry, List.ofFn_eq_map]
open RamanujanSelberg.CapelliMultilinearExpansion in
theorem capAlg : CapAlg := by
  intro n A _ _ E u hE
  constructor
  · let s0 := u + ((n : ℂ) - 1) / 2
    let ρ : Perm (Fin n) := Fin.revPerm
    let H : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix ρ id
    have a := Md_sum_smul_Fm_eq_det_smul hE s0 H
    have b : (fun k a => ∑ d, H k d • ShiftedColumnEntry E s0 k a d) = fun k a => ShiftedColumnEntry E s0 k a k.rev := by
      funext k a; simp [H, ρ, Matrix.one_apply, ite_smul]
    have c : OrderedColumnDet (fun k a => ShiftedColumnEntry E s0 k a k.rev) = (Perm.sign ρ : ℤ) • capelliReversedDet E u := by
      rw [CapelliMultilinearExpansion.rdet_eq_sum_perm, OrderedColumnDet, ← Equiv.sum_comp (Equiv.mulRight ρ), Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      show ((Perm.sign (τ * ρ) : ℤˣ) : ℤ) • op (fun k => ShiftedColumnEntry E s0 k ((τ * ρ) k) k.rev) = _
      rw [Perm.sign_mul, Units.val_mul, mul_comm, mul_smul]; rfl
    have d : H.det = ((Perm.sign ρ : ℤ) : ℂ) := by
      simp [H, det_permute]
    rw [b, c, ← CapelliMultilinearExpansion.capelliColumnDet_eq_orderedColumnDet, d, Int.cast_smul_eq_zsmul] at a
    rcases Int.units_eq_one_or (Perm.sign ρ) with h | h <;> simp [h] at a
    · exact a.symm
    · exact a.symm
  · intro g
    let s0 := u + ((n : ℂ) - 1) / 2
    have hQP : g⁻¹.val * g.val = 1 := Units.inv_mul g
    have hPQ : g.val * g⁻¹.val = 1 := Units.mul_inv g
    have b : (fun k a => ShiftedColumnEntry (fun a b => ∑ c, ∑ d, (g.val c a * g⁻¹.val b d) • E c d) s0 k a k) =
        fun k a => ∑ c, g.val c a • ∑ d, g⁻¹.val k d • ShiftedColumnEntry E s0 k c d := by
      funext k a
      have t : ∑ c, g.val c a * g⁻¹.val k c = if a = k then 1 else 0 := by
        have := congrFun (congrFun hQP k) a
        simp only [Matrix.mul_apply, Matrix.one_apply] at this
        simp only [mul_comm (g.val _ a), this, eq_comm]
      simp only [ShiftedColumnEntry, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.sum_smul, t]
      split_ifs <;> simp
    rw [CapelliMultilinearExpansion.capelliColumnDet_eq_orderedColumnDet, CapelliMultilinearExpansion.capelliColumnDet_eq_orderedColumnDet E]
    change OrderedColumnDet (fun k a => ShiftedColumnEntry (fun a b => ∑ c, ∑ d, (g.val c a * g⁻¹.val b d) • E c d) s0 k a k) = OrderedColumnDet _
    rw [b, Md_sum_smul_eq_det_smul g.val (fun k c => ∑ d, g⁻¹.val k d • ShiftedColumnEntry E s0 k c d), Md_sum_smul_Fm_eq_det_smul hE s0 g⁻¹.val, smul_smul, ← det_mul, hPQ]
    simp [s0]
end RamanujanSelberg
end
end
