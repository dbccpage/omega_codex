import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrossModuleInvariants
open ArtinAllFieldsProofs.TwoBlockLinking ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Matrix
set_option linter.unusedSimpArgs false

variable {n : ℕ} {C : Cut n} {k : Type} [Field k]

def phi (C : Cut n) (v : IxH C → k) : MatrixVectorAlgebra n k × k := ∑ b, v b • basisH C b

theorem coordH_sum (f : IxH C → MatrixVectorAlgebra n k × k) (v : IxH C → k) (a : IxH C) :
    coordH C (∑ b, v b • f b) a = ∑ b, v b * coordH C (f b) a := by
  rcases a with il | j | j <;> simp [coordH, Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, Finset.sum_apply]

theorem hMat_mulVec (x : MatrixVectorAlgebra n k) (v : IxH C → k) : hMat C x *ᵥ v = coordH C (adL x (phi C v)) := by
  funext a
  have e : adL x (phi C v) = ∑ b, v b • adL x (basisH C b) := by
    refine Prod.ext ?_ ?_
    · simp [adL, phi, Prod.fst_sum, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    · simp [adL, phi, Prod.snd_sum]
  rw [e, coordH_sum]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem phi_y (v : IxH C → k) (i l : Fin (n + 1)) : (phi C v).1.y i l =
    if h : ¬ (InCutBlock C i ↔ InCutBlock C l) then v (.inl ⟨(i, l), h⟩)
      else if i = l ∧ ¬ InCutBlock C i then v (.inr (.inr ())) else 0 := by
  simp only [phi, Fintype.sum_sum_type, Prod.fst_add, Prod.fst_sum, MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.sum_y, Fintype.sum_unique, basisH,
    Prod.smul_fst, MatrixVectorAlgebra.smul_y, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [MatrixVectorAlgebra.z, MatrixVectorAlgebra.e, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.zero_y, Matrix.zero_apply, mul_zero, zero_add, Matrix.single_apply, apply_ite MatrixVectorAlgebra.y,
    ite_apply, apply_ite (fun m : Matrix (Fin (n + 1)) (Fin (n + 1)) k => m i l), mul_ite, mul_one]
  by_cases hb : InCutBlock C i ↔ InCutBlock C l
  · rw [dif_neg (not_not.2 hb), Finset.sum_eq_zero fun b _ => if_neg fun e => b.2 (by rw [e.1, e.2]; exact hb), zero_add]
    by_cases h' : i = l ∧ ¬ InCutBlock C i
    · obtain ⟨rfl, o⟩ := h'
      rw [Fintype.sum_eq_single i fun a ha => ?_, if_neg o, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, o⟩, mul_one]
      split_ifs with o' e
      · rfl
      · exact absurd e.1 ha
      · rfl
    · rw [if_neg h', Finset.sum_eq_zero fun a _ => ?_, mul_zero]
      split_ifs with o e
      · rfl
      · exact absurd ⟨e.1.symm.trans e.2, by rwa [← e.1]⟩ h'
      · rfl
  · rw [dif_pos hb, Fintype.sum_eq_single ⟨(i, l), hb⟩ fun b hb' => if_neg fun e => hb' (Subtype.ext (Prod.ext e.1 e.2)),
      if_pos ⟨rfl, rfl⟩, Finset.sum_eq_zero fun a _ => ?_, mul_zero, add_zero]
    split_ifs with o e
    · rfl
    · exact absurd (by rw [← e.1, ← e.2]) hb
    · rfl

theorem phi_u (v : IxH C → k) (j : Fin n) : (phi C v).1.u j = if j = edgeIndex C then v (.inr (.inl ())) else 0 := by
  simp [phi, Fintype.sum_sum_type, Prod.fst_sum, basisH, MatrixVectorAlgebra.z, MatrixVectorAlgebra.e, Finset.sum_apply, apply_ite MatrixVectorAlgebra.u, Pi.single_apply]

theorem phi_two (v : IxH C → k) : (phi C v).2 = v (.inr (.inr ())) := by
  simp [phi, Prod.snd_sum, Fintype.sum_sum_type, basisH]

theorem btw_same {i m l : Fin (n + 1)} (hb : InCutBlock C i ↔ InCutBlock C l) (h : i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) :
    (InCutBlock C m ↔ InCutBlock C l) := by
  have := C.sum
  cases hf : C.first <;> simp [InCutBlock, Cut.c, hf] at * <;> omega

theorem conj_block {x : MatrixVectorAlgebra n k} (hx : IsUnit x) (v : IxH C → k) {i l : Fin (n + 1)} (hb : InCutBlock C i ↔ InCutBlock C l) :
    (x * (phi C v).1 * Ring.inverse x).y i l = (phi C v).1.y i l := by
  classical
  set c : k := if InCutBlock C i then 0 else v (.inr (.inr ())) with hc
  have hw : ∀ a b : Fin (n + 1), (InCutBlock C a ↔ InCutBlock C i) → (InCutBlock C b ↔ InCutBlock C i) →
      (phi C v).1.y a b = if a = b then c else 0 := fun a b ha hb' => by
    rw [phi_y, dif_neg (fun h => h (ha.trans hb'.symm)), hc]
    by_cases e : a = b <;> by_cases o : InCutBlock C i <;> simp [e, o, ha, hb']
  have one : ∀ m, (InCutBlock C m ↔ InCutBlock C i) → (x * (phi C v).1).y i m = x.y i m * c := fun m hm => by
    rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Fintype.sum_eq_single m fun m' ne => ?_, cst_right, one_mul, hw m m hm hm, if_pos rfl]
    rw [cst_zero]
    split_ifs with h
    · rw [hw m' m ((btw_same hm.symm h).trans hm) hm, if_neg ne, mul_zero]
    · simp
  have inv := congrArg (fun z : MatrixVectorAlgebra n k => z.y i l) (Ring.mul_inverse_cancel x hx)
  simp only [MatrixVectorAlgebra.mul_y, orderMul_apply, MatrixVectorAlgebra.one_y] at inv
  rw [MatrixVectorAlgebra.mul_y, orderMul_apply]
  trans c * ∑ m, cst (0 : Fin n → k) i m l * x.y i m * (Ring.inverse x).y m l
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [cst_zero]
    split_ifs with h
    · rw [one m ((btw_same hb h).trans hb.symm)]; ring
    · simp
  · rw [inv, hw i l Iff.rfl hb.symm, Matrix.one_apply]
    split_ifs <;> simp

theorem diag_ne_zero {x : MatrixVectorAlgebra n k} (hx : IsUnit x) (i : Fin (n + 1)) : x.y i i ≠ 0 := fun h => by
  have inv := congrArg (fun z : MatrixVectorAlgebra n k => z.y i i) (Ring.mul_inverse_cancel x hx)
  simp [triangularAlgebraMul_zero_apply_diag, h] at inv

variable {x : MatrixVectorAlgebra n k}

theorem conj_y (hx : IsUnit x) {v : IxH C → k} (h : ∀ il, (hMat C x *ᵥ v) (.inl il) = v (.inl il)) :
    (x * (phi C v).1 * Ring.inverse x).y = (phi C v).1.y := by
  refine Matrix.ext fun i l => ?_
  by_cases hb : InCutBlock C i ↔ InCutBlock C l
  · exact conj_block hx v hb
  · rw [phi_y, dif_pos hb, ← h ⟨(i, l), hb⟩, hMat_mulVec]
    rfl

theorem comm_y (hx : IsUnit x) {v : IxH C → k} (h : ∀ il, (hMat C x *ᵥ v) (.inl il) = v (.inl il)) :
    triangularAlgebraMul 0 x.y (phi C v).1.y = triangularAlgebraMul 0 (phi C v).1.y x.y := by
  have e := congrArg MatrixVectorAlgebra.y (show x * (phi C v).1 = x * (phi C v).1 * Ring.inverse x * x by
    rw [mul_assoc _ (Ring.inverse x) x, Ring.inverse_mul_cancel x hx, mul_one])
  rwa [MatrixVectorAlgebra.mul_y, MatrixVectorAlgebra.mul_y _ x, conj_y hx h] at e

theorem inv_of_rows (hx : IsUnit x) (hd : Function.Injective fun i => x.y i i) {v : IxH C → k}
    (h : ∀ il, (hMat C x *ᵥ v) (.inl il) = v (.inl il)) : hMat C x *ᵥ v = v := by
  funext a
  rcases a with il | j | j
  · exact h il
  · rw [hMat_mulVec]
    show (x * (phi C v).1 * Ring.inverse x).u (edgeIndex C) = _
    set w := (phi C v).1 with hw
    set e := edgeIndex C
    have hu := congrArg (fun z : MatrixVectorAlgebra n k => z.u e) (show x * w = x * w * Ring.inverse x * x by
      rw [mul_assoc _ (Ring.inverse x) x, Ring.inverse_mul_cancel x hx, mul_one])
    simp only [MatrixVectorAlgebra.mul_u (x * w * Ring.inverse x), conj_y hx h] at hu
    simp only [MatrixVectorAlgebra.mul_u x w] at hu
    rw [show (x * w * Ring.inverse x).y = w.y from conj_y hx h] at hu
    have c1 := congrFun (congrFun (comm_y hx h) e.castSucc) e.succ
    have c2 := congrFun (congrFun (comm_y hx h) e.succ) e.castSucc
    rw [triangularAlgebraMul_zero_apply_adjacent _ _ (.inl rfl), triangularAlgebraMul_zero_apply_adjacent _ _ (.inl rfl)] at c1
    rw [triangularAlgebraMul_zero_apply_adjacent _ _ (.inr rfl), triangularAlgebraMul_zero_apply_adjacent _ _ (.inr rfl)] at c2
    rw [← hw] at c1 c2
    have hne : x.y e.castSucc e.castSucc - x.y e.succ e.succ ≠ 0 :=
      sub_ne_zero.2 (hd.ne (Fin.castSucc_lt_succ).ne)
    have key : x.y e.succ e.castSucc * w.y e.castSucc e.succ = w.y e.succ e.castSucc * x.y e.castSucc e.succ := by
      refine mul_left_cancel₀ hne ?_
      linear_combination x.y e.succ e.castSucc * c1 + x.y e.castSucc e.succ * c2
    have hz : (x * w * Ring.inverse x).u e = w.u e := by
      refine mul_right_cancel₀ (diag_ne_zero hx e.succ) ?_
      linear_combination key - hu
    rw [hz, hw, phi_u, if_pos rfl]
  · rw [hMat_mulVec]
    exact phi_two v

theorem eq_zero_of_rows (hx : IsUnit x) (hd : Function.Injective fun i => x.y i i) {v : IxH C → k}
    (hT : v (.inr (.inr ())) = 0) (h : ∀ il, (hMat C x *ᵥ v) (.inl il) = v (.inl il)) (il) : v (.inl il) = 0 := by
  have key : ∀ (d : ℕ) (i l : Fin (n + 1)), max i.1 l.1 - min i.1 l.1 = d → (phi C v).1.y i l = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i l e
      rcases eq_or_ne i l with rfl | ne
      · rw [phi_y, dif_neg (by simp), hT, ite_self]
      have c := congrFun (congrFun (comm_y hx h) i) l
      rw [orderMul_apply, orderMul_apply, Fintype.sum_eq_single i fun m hm => ?_, Fintype.sum_eq_single l fun m hm => ?_,
        cst_left, cst_right] at c
      · refine (mul_eq_zero.1 (?_ : (x.y i i - x.y l l) * (phi C v).1.y i l = 0)).resolve_left (sub_ne_zero.2 (hd.ne ne))
        linear_combination c
      · rw [cst_zero]
        split_ifs with hb
        · have := Fin.val_ne_of_ne hm
          rw [ih _ (by omega) i m rfl, mul_zero, zero_mul]
        · simp
      · rw [cst_zero]
        split_ifs with hb
        · have := Fin.val_ne_of_ne hm
          rw [ih _ (by omega) m l rfl, mul_zero]
        · simp
  have := key _ il.1.1 il.1.2 rfl
  rwa [phi_y, dif_pos il.2] at this

theorem col_z (M : MatrixVectorAlgebra n k) (il) : hMat C M (.inl il) (.inr (.inl ())) = 0 := by
  show (M * MatrixVectorAlgebra.z (edgeIndex C) * Ring.inverse M).y il.1.1 il.1.2 = 0
  simp [MatrixVectorAlgebra.z]

def sub₁ (C : Cut n) (M : Matrix (IxH C) (IxH C) k) :=
  (M - 1).submatrix (Sum.inl : {il : Fin (n + 1) × Fin (n + 1) // ¬ (InCutBlock C il.1 ↔ InCutBlock C il.2)} → IxH C) Sum.inl

def invVec (C : Cut n) (M : Matrix (IxH C) (IxH C) k) (c e : k) : IxH C → k :=
  Sum.elim ((sub₁ C M).adjugate *ᵥ fun il => -c * M (.inl il) (.inr (.inr ())))
    (Sum.elim (fun _ => (sub₁ C M).det * e) fun _ => (sub₁ C M).det * c)

theorem rows_eq (x : MatrixVectorAlgebra n k) (v : IxH C → k) (il) : (hMat C x *ᵥ v) (.inl il) = v (.inl il) +
    (sub₁ C (hMat C x) *ᵥ fun b => v (.inl b)) il + hMat C x (.inl il) (.inr (.inr ())) * v (.inr (.inr ())) := by
  simp only [Matrix.mulVec, dotProduct, sub₁, Matrix.submatrix_apply, Matrix.sub_apply, Fintype.sum_sum_type, sub_mul,
    Finset.sum_sub_distrib, Matrix.one_apply, Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Fintype.sum_unique, col_z]
  rw [show hMat C x (.inl il) (.inr (.inl default)) = 0 from col_z x il]
  ring!

theorem hMat_invVec (hx : IsUnit x) (hd : Function.Injective fun i => x.y i i) (c e : k) :
    hMat C x *ᵥ invVec C (hMat C x) c e = invVec C (hMat C x) c e := by
  refine inv_of_rows hx hd fun il => ?_
  rw [rows_eq]
  simp only [invVec, Sum.elim_inl, Sum.elim_inr]
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem invVec_eq {a : IxH C → k} (ha : hMat C x *ᵥ a = a) :
    invVec C (hMat C x) (a (.inr (.inr ()))) (a (.inr (.inl ()))) = (sub₁ C (hMat C x)).det • a := by
  have e : (fun il => -a (.inr (.inr ())) * hMat C x (.inl il) (.inr (.inr ()))) =
      sub₁ C (hMat C x) *ᵥ fun b => a (.inl b) := funext fun il => by
    have := rows_eq x a il
    rw [ha] at this
    linear_combination this
  funext b
  rcases b with il | j | j
  · simp only [invVec, Sum.elim_inl, e, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  · rfl
  · rfl

theorem det_ne_zero (hx : IsUnit x) (hd : Function.Injective fun i => x.y i i) : (sub₁ C (hMat C x)).det ≠ 0 := fun h => by
  obtain ⟨u, hu, hu'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hu (funext fun il => eq_zero_of_rows hx hd (v := Sum.elim u 0) rfl (fun il => ?_) il)
  rw [rows_eq]
  simp [hu']

theorem adMat_diag (x : MatrixVectorAlgebra n k) (i l : Fin (n + 1)) :
    adMat x (.inl (i, l)) (.inl (i, l)) = x.y i i * (Ring.inverse x).y l l := by
  show (x * MatrixVectorAlgebra.e i l * Ring.inverse x).y i l = _
  rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Fintype.sum_eq_single l fun m hm => ?_, cst_right, one_mul]
  · rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Fintype.sum_eq_single i fun m hm => ?_, cst_left, one_mul]
    · simp [MatrixVectorAlgebra.e]
    · simp [MatrixVectorAlgebra.e, Matrix.single_apply, hm.symm]
  · rw [MatrixVectorAlgebra.mul_y, orderMul_apply, Finset.sum_eq_zero fun m' _ => ?_, mul_zero, zero_mul]
    simp [MatrixVectorAlgebra.e, Matrix.single_apply, hm.symm]

theorem adMat_diag_eq_one (hx : IsUnit x) (i l : Fin (n + 1)) :
    adMat x (.inl (i, l)) (.inl (i, l)) = 1 ↔ x.y i i = x.y l l := by
  have inv : x.y l l * (Ring.inverse x).y l l = 1 := by
    simpa [triangularAlgebraMul_zero_apply_diag] using congrArg (fun z : MatrixVectorAlgebra n k => z.y l l) (Ring.mul_inverse_cancel x hx)
  rw [adMat_diag]
  constructor <;> intro h
  · linear_combination x.y l l * h - x.y i i * inv
  · rw [h, inv]

variable {A T : Type} [CommRing A] [IsNoetherianRing A] [Algebra A k] [TopologicalSpace T]

theorem exists_nhd (X : T → MatrixVectorAlgebra n k) (hX : ∀ g, IsUnit (X g)) (hM : ∀ a b, IsCont A fun g => hMat C (X g) a b)
    (hD : ∀ a, IsCont A fun g => adMat (X g) a a) {y : T → IxH C → k} (hy : IsCont A y) {g₀ : T}
    (hd : Function.Injective fun i => (X g₀).y i i) {a : IxH C → k} (ha : hMat C (X g₀) *ᵥ a = a) (hne : y g₀ ⬝ᵥ a ≠ 0) :
    ∃ W : Set T, IsOpen W ∧ g₀ ∈ W ∧ ∀ g ∈ W, ∃ a', hMat C (X g) *ᵥ a' = a' ∧ y g ⬝ᵥ a' ≠ 0 := by
  classical
  let M := fun g => hMat C (X g)
  let c := a (.inr (.inr ()))
  let e := a (.inr (.inl ()))
  let F := fun g => (y g ⬝ᵥ invVec C (M g) c e) * ∏ q : Fin (n + 1) × Fin (n + 1), if q.1 = q.2 then 1 else adMat (X g) (.inl q) (.inl q) - 1
  have hN : ∀ i l, IsCont A fun g => sub₁ C (M g) i l := fun i l => (hM _ _).sub (.const _)
  have hdet : IsCont A fun g => (sub₁ C (M g)).det := IsCont.det hN
  have hadj : ∀ i l, IsCont A fun g => (sub₁ C (M g)).adjugate i l := fun i l => by
    simp only [Matrix.adjugate_apply]
    refine IsCont.det fun r s => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact .const _
    · exact hN r s
  have hv : ∀ b, IsCont A fun g => invVec C (M g) c e b := fun b => by
    rcases b with il | j | j
    · exact IsCont.sum _ fun s _ => (hadj il s).mul ((IsCont.const _).mul (hM _ _))
    · exact hdet.mul (.const _)
    · exact hdet.mul (.const _)
  have hF : IsCont A F := (IsCont.sum _ fun b _ => (hy.apply b).mul (hv b)).mul <| IsCont.prod _ fun q _ => by
    split_ifs
    · exact .const _
    · exact (hD _).sub (.const _)
  refine ⟨{g | F g ≠ 0}, hF.isClosed_zero.isOpen_compl, ?_, fun g hg => ?_⟩
  · show F g₀ ≠ 0
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun q _ => ?_)
    · show y g₀ ⬝ᵥ invVec C (hMat C (X g₀)) c e ≠ 0
      rw [invVec_eq ha, dotProduct_smul]
      exact mul_ne_zero (det_ne_zero (hX g₀) hd) hne
    · split_ifs with h
      · exact one_ne_zero
      · exact sub_ne_zero.2 fun e' => h (hd ((adMat_diag_eq_one (hX g₀) _ _).1 e'))
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (show F g ≠ 0 from hg)
    refine ⟨_, hMat_invVec (hX g) (fun i l e' => by_contra fun h => ?_) c e, h1⟩
    have := Finset.prod_ne_zero_iff.1 h2 (i, l) (Finset.mem_univ _)
    rw [if_neg h] at this
    exact this (sub_eq_zero.2 ((adMat_diag_eq_one (hX g) _ _).2 e'))

end ArtinAllFieldsProofs.CrossModuleInvariants
